import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.FormalGroupAlongSection
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.MultiplicationMap.JacobianFiniteFlat
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RelativeGroupLaw.JacobianMultiplicationSurjectiveOfFlat
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.MultiplicationMap.JacobianFlatOfQuasiFinite
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.TorsionSubschemes.JacobianKernelBaseChange
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.AbelianSchemes.JacobianPullback
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.TorsionSubschemes.JacobianKernelRank
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_surjective_schemeNsmul_of_forall_surjective_fibre_schemeNsmul


universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

set_option maxHeartbeats 1600000

theorem FibSurj.surjective_of_forall_surjective_schemeFibreEndo'
    {S X : Scheme.{u}} (f : X ⟶ S) (h : X ⟶ X) (hh : h ≫ f = f)
    (exists_place_above₆ : ∀ s : S, Surjective (schemeFibreEndo f h hh s)) :
    Surjective h := by
  rw [surjective_iff]
  intro x

  obtain ⟨x', hx'⟩ : x ∈ Set.range (f.fiberι (f.base x)) := by
    rw [Scheme.Hom.range_fiberι]
    exact rfl
  obtain ⟨y', hy'⟩ := (exists_place_above₆ (f.base x)).1 x'
  refine ⟨(pullback.fst f (S.fromSpecResidueField (f.base x))).base y', ?_⟩
  have key : (schemeFibreEndo f h hh (f.base x) ≫ pullback.fst f (S.fromSpecResidueField (f.base x))) y' =
      (pullback.fst f (S.fromSpecResidueField (f.base x)) ≫ h) y' := by
    rw [schemeFibreEndo_fst]
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hy'] at key

  rw [← key]
  exact hx'

theorem solution
    {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
    (G : RelativeGroupLaw R f) (n : ℕ)
    (exists_place_above₆ : ∀ s : (Spec (CommRingCat.of R) : Scheme.{u}), Surjective ((G.fibre s).schemeNsmul n)) :
    Surjective (G.schemeNsmul n) := by
  apply FibSurj.surjective_of_forall_surjective_schemeFibreEndo' f (G.schemeNsmul n) (G.schemeNsmul_over n)
  intro s
  rw [← GoodReductionJacobian.RelativeGroupLaw.fibre_schemeNsmul_eq_schemeFibreEndo]
  exact exists_place_above₆ s
end S_GoodReductionJacobian_RelativeGroupLaw_surjective_schemeNsmul_of_forall_surjective_fibre_schemeNsmul
end FermatProofs
section


universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

theorem GoodReductionJacobian.RelativeGroupLaw.surjective_schemeNsmul_of_forall_surjective_fibre_schemeNsmul
    {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
    (G : RelativeGroupLaw R f) (n : ℕ)
    (exists_place_above₆ : ∀ s : (Spec (CommRingCat.of R) : Scheme.{u}), Surjective ((G.fibre s).schemeNsmul n)) :
    Surjective (G.schemeNsmul n) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_surjective_schemeNsmul_of_forall_surjective_fibre_schemeNsmul.solution
end
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_isFinite_flat_schemeKerStr_and_schemeNsmul_of_abelianSchemePropertyBundle


p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_isFinite_flat_schemeKerStr_and_schemeNsmul_of_abelianSchemePropertyBundle.AlgebraicGeometry NeronModelInfra GoodReductionJacobian"

universe u

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "HasRingHomProperty.iff_of_isAffine IsZariskiLocalAtTarget.restrict Surjective IsZariskiLocalAtSource.iff_of_iSup_eq_top morphismRestrict_comp SmoothOfRelativeDimension Scheme.Hom iSup_affineOpens_eq_top LocallyQuasiFinite IsFinite IsAffine IsZariskiLocalAtTarget LocallyOfFiniteType Spec IsIntegral Spec.map Scheme Smooth IsZariskiLocalAtSource Scheme.Hom.comp_appTop Flat HasRingHomProperty.comp_of_isOpenImmersion Scheme.Hom.finrank_of_isPullback smoothOfRelativeDimension_isStableUnderBaseChange morphismRestrict_ι_assoc IsZariskiLocalAtTarget.iff_of_iSup_eq_top LocallyOfFinitePresentation HasRingHomProperty"
p2m_open "AlgebraicGeometry"

namespace LocallyOfFinitePresentation
p2m_open_scoped "AlgebraicGeometry.LocallyOfFinitePresentation" in

private theorem _root_.AlgebraicGeometry.LocallyOfFinitePresentation.locallyOfFinitePresentation_of_comp_of_finiteType
    {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (hg : LocallyOfFiniteType g)
    (h : LocallyOfFinitePresentation (f ≫ g)) : LocallyOfFinitePresentation f := by
  wlog hZ : IsAffine Z generalizing X Y Z
  · rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @LocallyOfFinitePresentation) _
      (g.iSup_preimage_eq_top (iSup_affineOpens_eq_top Z))]
    intro U
    have H := IsZariskiLocalAtTarget.restrict h U.1
    rw [morphismRestrict_comp] at H
    exact this _ _ (IsZariskiLocalAtTarget.restrict hg U.1) H inferInstance
  wlog hY : IsAffine Y generalizing X Y
  · rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @LocallyOfFinitePresentation) _
      (iSup_affineOpens_eq_top Y)]
    intro U
    have H := HasRingHomProperty.comp_of_isOpenImmersion @LocallyOfFinitePresentation
      (f ⁻¹ᵁ U.1).ι (f ≫ g) h
    rw [← morphismRestrict_ι_assoc] at H
    exact this _ _
      (HasRingHomProperty.comp_of_isOpenImmersion @LocallyOfFiniteType U.1.ι g hg) H inferInstance
  wlog hX : IsAffine X generalizing X
  · rw [IsZariskiLocalAtSource.iff_of_iSup_eq_top (P := @LocallyOfFinitePresentation) _
      (iSup_affineOpens_eq_top X)]
    intro U
    have H := HasRingHomProperty.comp_of_isOpenImmersion @LocallyOfFinitePresentation
      U.1.ι (f ≫ g) h
    rw [← Category.assoc] at H
    exact this _ H inferInstance
  rw [HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFinitePresentation)] at h ⊢
  rw [HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType)] at hg
  rw [Scheme.Hom.comp_appTop, CommRingCat.hom_comp] at h
  exact RingHom.FinitePresentation.of_comp_finiteType _ h hg

end LocallyOfFinitePresentation
p2m_export "AlgebraicGeometry" "LocallyOfFinitePresentation.locallyOfFinitePresentation_of_comp_of_finiteType"
p2m_open_scoped "AlgebraicGeometry.LocallyOfFinitePresentation" in

theorem LocallyOfFinitePresentation.locallyOfFinitePresentation_of_comp_eq {X Y S : Scheme.{u}} (Φ : X ⟶ Y) (f : X ⟶ S)
    (g : Y ⟶ S) (hΦ : Φ ≫ g = f) [LocallyOfFinitePresentation f] [LocallyOfFiniteType g] :
    LocallyOfFinitePresentation Φ := by
  have : LocallyOfFinitePresentation (Φ ≫ g) := by rw [hΦ]; infer_instance
  exact .locallyOfFinitePresentation_of_comp_of_finiteType Φ g ‹_› ‹_›

end AlgebraicGeometry

namespace NsmulKernelFiniteFlat

theorem schemeNsmul_props {B : Type} [CommRing B] [IsNoetherianRing B] {A : Scheme.{0}}
    {f : A ⟶ Spec (CommRingCat.of B)} (L : RelativeGroupLaw B f) (hc : L.IsCommutative)
    (hA : AbelianSchemePropertyBundle B f) (n : ℕ) (hn : n ≠ 0) :
    IsFinite (L.schemeNsmul n) ∧ Flat (L.schemeNsmul n) ∧ LocallyOfFinitePresentation (L.schemeNsmul n) ∧
      Surjective (L.schemeNsmul n) := by
  have hn' : 0 < n := Nat.pos_of_ne_zero hn
  obtain ⟨hfin, hflat⟩ := RelativeGroupLaw.isFinite_and_flat_schemeNsmul L hA (fun t x y => hc t x y) n hn'
  have : Smooth f := hA.smooth
  have hlfp : LocallyOfFinitePresentation (L.schemeNsmul n) :=
    LocallyOfFinitePresentation.locallyOfFinitePresentation_of_comp_eq _ f f (L.schemeNsmul_over n)
  have hsurj : Surjective (L.schemeNsmul n) := by
    refine RelativeGroupLaw.surjective_schemeNsmul_of_forall_surjective_fibre_schemeNsmul L n (fun s => ?_)
    have hAs := abelianSchemePropertyBundle_fibreStr hA s
    have hcs : (L.fibre s).IsCommutative := fun t' x y => by
      rw [RelativeGroupLaw.fibre_mul, RelativeGroupLaw.fibre_mul, hc.mul_comm]
    have : IsIntegral (RelativeGroupLaw.fibreScheme f s) := hAs.isIntegral_of_field
    have : Smooth (RelativeGroupLaw.fibreStr f s) := hAs.smooth
    have : LocallyQuasiFinite ((L.fibre s).schemeNsmul n) :=
      RelativeGroupLaw.locallyQuasiFinite_schemeNsmul_of_field (L.fibre s) hAs (fun t' x y => hcs t' x y) n hn'
    have : Flat ((L.fibre s).schemeNsmul n) :=
      RelativeGroupLaw.flat_schemeNsmul_of_locallyQuasiFinite_of_field (L.fibre s) n
    exact RelativeGroupLaw.surjective_schemeNsmul_of_flat_of_field (L.fibre s) hcs n
  exact ⟨hfin, hflat, hlfp, hsurj⟩

theorem finrank_schemeKerStr {B : Type} [CommRing B] {A : Scheme.{0}}
    {f : A ⟶ Spec (CommRingCat.of B)} (L : RelativeGroupLaw B f) (hc : L.IsCommutative)
    (hA : AbelianSchemePropertyBundle B f) (g : ℕ) [SmoothOfRelativeDimension g f] (n : ℕ) (hn : n ≠ 0)
    [IsFinite (L.schemeNsmul n)] [Flat (L.schemeNsmul n)] [LocallyOfFinitePresentation (L.schemeNsmul n)]
    (s : ↥(Spec (CommRingCat.of B))) :
    (L.schemeKerStr n).finrank s = n ^ (2 * g) := by
  classical

  let p : PrimeSpectrum B := s
  let κ : Type := p.asIdeal.ResidueField
  let K : Type := AlgebraicClosure κ
  let φ : B →+* K := (algebraMap κ K).comp (algebraMap B κ)
  let ι : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of B) := Spec.map (CommRingCat.ofHom φ)
  have hι : ι.base (IsLocalRing.closedPoint K) = s := by
    apply PrimeSpectrum.ext
    change Ideal.comap φ (IsLocalRing.maximalIdeal K) = p.asIdeal
    rw [Ideal.eq_bot_of_prime (IsLocalRing.maximalIdeal K), ← RingHom.ker_eq_comap_bot]
    ext x
    rw [RingHom.mem_ker, RingHom.comp_apply, map_eq_zero_iff _ (algebraMap κ K).injective,
      Ideal.algebraMap_residueField_eq_zero]

  have hg : IsPullback (pullback.fst f ι) (pullback.snd f ι) f ι := IsPullback.of_hasPullback f ι
  have hA' : AbelianSchemePropertyBundle K (pullback.snd f ι) := hA.of_isPullback hg
  have hmul : ∀ {T : Scheme.{0}} (t' : T ⟶ Spec (CommRingCat.of K)) (P Q : SchemeHomOver t' (pullback.snd f ι)),
      ((L.baseChange ι).mul t' P Q).1 ≫ pullback.fst f ι =
        (L.mul (t' ≫ Spec.map (CommRingCat.ofHom φ))
          ⟨P.1 ≫ pullback.fst f ι, by rw [Category.assoc, hg.w, ← Category.assoc, P.2]⟩
          ⟨Q.1 ≫ pullback.fst f ι, by rw [Category.assoc, hg.w, ← Category.assoc, Q.2]⟩).1 := by
    intro T t' P Q
    rw [RelativeGroupLaw.baseChange_mul, RelativeGroupLaw.baseChangePointOfBase_coe, pullback.lift_fst]
    rfl
  obtain ⟨π, hsq, -⟩ :=
    RelativeGroupLaw.exists_isPullback_schemeKerStr_of_isPullback φ L (L.baseChange ι) (pullback.fst f ι) hg hmul n
  have : Flat (L.schemeKerStr n) := inferInstance
  have : IsFinite (L.schemeKerStr n) := inferInstance
  have h1 := Scheme.Hom.finrank_of_isPullback π ((L.baseChange ι).schemeKerStr n) (L.schemeKerStr n) ι hsq
    (IsLocalRing.closedPoint K)
  have := AlgebraicGeometry.smoothOfRelativeDimension_isStableUnderBaseChange (n := g)
  have : SmoothOfRelativeDimension g (pullback.snd f ι) :=
    MorphismProperty.pullback_snd (P := @SmoothOfRelativeDimension g) f ι inferInstance
  have h2 := (RelativeGroupLaw.isFinite_schemeKerStr_and_finrank_eq_pow_and_finrank_schemeNsmul_eq_pow K
    (pullback.snd f ι) (L.baseChange ι) (hc.baseChange ι) hA' g n hn).2.1
  rw [h2] at h1
  change n ^ (2 * g) = (L.schemeKerStr n).finrank (ι.base (IsLocalRing.closedPoint K)) at h1
  rw [hι] at h1
  rw [← h1]

end NsmulKernelFiniteFlat

theorem solution
    {B : Type} [CommRing B] [IsNoetherianRing B] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of B)}
    (L : RelativeGroupLaw B f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle B f)
    (g : ℕ) [SmoothOfRelativeDimension g f] (n : ℕ) (hn : n ≠ 0) :
    IsFinite (L.schemeKerStr n) ∧ Flat (L.schemeKerStr n) ∧ LocallyOfFinitePresentation (L.schemeKerStr n) ∧
      (∀ s : ↥(Spec (CommRingCat.of B)), (L.schemeKerStr n).finrank s = n ^ (2 * g)) ∧
      IsFinite (L.schemeNsmul n) ∧ Flat (L.schemeNsmul n) ∧ LocallyOfFinitePresentation (L.schemeNsmul n) ∧
      Surjective (L.schemeNsmul n) := by
  obtain ⟨h1, h2, h3, h4⟩ := NsmulKernelFiniteFlat.schemeNsmul_props L hc hA n hn
  have := h1; have := h2; have := h3
  exact ⟨inferInstance, inferInstance, inferInstance, fun s => NsmulKernelFiniteFlat.finrank_schemeKerStr L hc hA g n hn s,
    h1, h2, h3, h4⟩
end S_GoodReductionJacobian_RelativeGroupLaw_isFinite_flat_schemeKerStr_and_schemeNsmul_of_abelianSchemePropertyBundle
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

theorem GoodReductionJacobian.RelativeGroupLaw.isFinite_flat_schemeKerStr_and_schemeNsmul_of_abelianSchemePropertyBundle
    {B : Type} [CommRing B] [IsNoetherianRing B] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of B)}
    (L : RelativeGroupLaw B f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle B f)
    (g : ℕ) [SmoothOfRelativeDimension g f] (n : ℕ) (hn : n ≠ 0) :
    IsFinite (L.schemeKerStr n) ∧ Flat (L.schemeKerStr n) ∧ LocallyOfFinitePresentation (L.schemeKerStr n) ∧
      (∀ s : ↥(Spec (CommRingCat.of B)), (L.schemeKerStr n).finrank s = n ^ (2 * g)) ∧
      IsFinite (L.schemeNsmul n) ∧ Flat (L.schemeNsmul n) ∧ LocallyOfFinitePresentation (L.schemeNsmul n) ∧
      Surjective (L.schemeNsmul n) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_isFinite_flat_schemeKerStr_and_schemeNsmul_of_abelianSchemePropertyBundle.solution
end
