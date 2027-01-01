import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.FramedPolarised.ThetaAdaptedOfPullback
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.FramedPolarised.PullbackExists
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.FramedPolarised.ReframeExists
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisedDescent.ZariskiGluing
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.ModuliSpaces.PolarisedAbelianSchemes.FineModuliFramedQuotient
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Quotients.FiniteQuotientQuasiProjective
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.ThetaGroup.LocalThetaStructureBaseChange
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.ThetaGroup.LocalThetaStructureEtaleDescent
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.FramedPolarised.ThetaAdaptedOfIso
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisedDescent.FaithfullyFlatDescent
namespace FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_IsFineModuli_exists_pt_of_isClosedImmersion_of_iff_exists_comp_eq


attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

theorem solution
    (g N n : ℕ) (B : Type) [CommRing B]
    (H : Scheme.{0}) (πH : H ⟶ Spec (CommRingCat.of B))
    (ptH : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)),
      FramedPolarisedAbelianScheme g N n S → SchemeHomOver s πH)
    (hH : FramedPolarisedAbelianScheme.IsFineModuli g N n H πH ptH)
    (hsep : IsSeparated πH) (hqc : QuasiCompact πH) (hfp : LocallyOfFinitePresentation πH)
    (hAF : ∀ F : Finset H, ∃ U : H.Opens, IsAffineOpen U ∧ ∀ x ∈ F, x ∈ U)
    (hQP : (∃ (qpm : ℕ) (qpι : H ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (qpm + 1)) B)), IsImmersion qpι ∧ qpι ≫ ProjSpace.π B qpm = πH))
    (Θ : ∀ (S : Type) [CommRing S], FramedPolarisedAbelianScheme g N n S → Prop)
    (HΘ : Scheme.{0}) (ι : HΘ ⟶ H) (hι : IsClosedImmersion ι) (hιfp : LocallyOfFinitePresentation ι)
    (hΘ : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B))
      (X : FramedPolarisedAbelianScheme g N n S),
      Θ S X ↔ ∃ y : Spec (CommRingCat.of S) ⟶ HΘ, y ≫ ι = (ptH S s X).1) :
    ∃ (ptΘ : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B))
        (X : FramedPolarisedAbelianScheme g N n S), Θ S X → SchemeHomOver s (ι ≫ πH)),
      (∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B))
        (X : FramedPolarisedAbelianScheme g N n S) (hX : Θ S X), (ptΘ S s X hX).1 ≫ ι = (ptH S s X).1) ∧
      (∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B))
        (X X' : FramedPolarisedAbelianScheme g N n S) (hX : Θ S X) (hX' : Θ S X'),
        FramedPolarisedAbelianScheme.Iso X X' → ptΘ S s X hX = ptΘ S s X' hX') ∧
      (∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
        (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)) (s' : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of B)),
        Spec.map (CommRingCat.ofHom φ) ≫ s = s' →
        ∀ (X : FramedPolarisedAbelianScheme g N n S) (X' : FramedPolarisedAbelianScheme g N n S') (hX : Θ S X) (hX' : Θ S' X'),
        FramedPolarisedAbelianScheme.IsPullback φ X X' →
        (ptΘ S' s' X' hX').1 = Spec.map (CommRingCat.ofHom φ) ≫ (ptΘ S s X hX).1) ∧
      (∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)) (x : SchemeHomOver s (ι ≫ πH)),
        ∃ (X : FramedPolarisedAbelianScheme g N n S) (hX : Θ S X), ptΘ S s X hX = x) ∧
      (∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B))
        (X X' : FramedPolarisedAbelianScheme g N n S) (hX : Θ S X) (hX' : Θ S X'), ptΘ S s X hX = ptΘ S s X' hX' →
        FramedPolarisedAbelianScheme.Iso X X') ∧
      IsSeparated (ι ≫ πH) ∧ QuasiCompact (ι ≫ πH) ∧ LocallyOfFinitePresentation (ι ≫ πH) ∧
      (∀ F : Finset HΘ, ∃ U : HΘ.Opens, IsAffineOpen U ∧ ∀ x ∈ F, x ∈ U) ∧
      (∃ (qpn : ℕ) (qpι : HΘ ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (qpn + 1)) B)),
        IsImmersion qpι ∧ qpι ≫ ProjSpace.π B qpn = ι ≫ πH) := by
  classical
  have := hι
  have := hιfp
  have := hsep
  have := hqc
  have := hfp

  let ptΘ : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B))
      (X : FramedPolarisedAbelianScheme g N n S), Θ S X → SchemeHomOver s (ι ≫ πH) :=
    fun S _ s X hX => ⟨((hΘ S s X).mp hX).choose, by
      rw [← Category.assoc, ((hΘ S s X).mp hX).choose_spec]; exact (ptH S s X).2⟩
  have hfac : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B))
      (X : FramedPolarisedAbelianScheme g N n S) (hX : Θ S X), (ptΘ S s X hX).1 ≫ ι = (ptH S s X).1 :=
    fun S _ s X hX => ((hΘ S s X).mp hX).choose_spec
  refine ⟨ptΘ, hfac, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    intro S _ s X X' hX hX' e
    apply Subtype.ext
    rw [← cancel_mono ι, hfac S s X hX, hfac S s X' hX', hH.pt_iso S s X X' e]
  ·
    intro S S' _ _ φ s s' hss' X X' hX hX' hP
    rw [← cancel_mono ι, Category.assoc, hfac S' s' X' hX', hfac S s X hX]
    exact hH.pt_pullback S S' φ s s' hss' X X' hP
  ·
    intro S _ s x
    obtain ⟨X, hX⟩ := hH.pt_surjective S s ⟨x.1 ≫ ι, by rw [Category.assoc]; exact x.2⟩
    have hΘX : Θ S X := (hΘ S s X).mpr ⟨x.1, by rw [hX]⟩
    refine ⟨X, hΘX, Subtype.ext ?_⟩
    rw [← cancel_mono ι, hfac S s X hΘX, hX]
  ·
    intro S _ s X X' hX hX' h
    apply hH.pt_injective S s X X'
    apply Subtype.ext
    rw [← hfac S s X hX, ← hfac S s X' hX', h]
  · infer_instance
  · infer_instance
  · infer_instance
  ·
    intro F
    obtain ⟨U, hU, hFU⟩ := hAF (F.image ι.base)
    refine ⟨ι ⁻¹ᵁ U, hU.preimage ι, fun x hx => ?_⟩
    exact hFU _ (Finset.mem_image_of_mem _ hx)
  ·
    obtain ⟨qpm, qpι, hqpι, hq⟩ := hQP
    have := hqpι
    exact ⟨qpm, ι ≫ qpι, inferInstance, by rw [Category.assoc, hq]⟩
end S_AlgebraicGeometry_FramedPolarisedAbelianScheme_IsFineModuli_exists_pt_of_isClosedImmersion_of_iff_exists_comp_eq
end FermatProofs
section


attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

theorem AlgebraicGeometry.FramedPolarisedAbelianScheme.IsFineModuli.exists_pt_of_isClosedImmersion_of_iff_exists_comp_eq
    (g N n : ℕ) (B : Type) [CommRing B]
    (H : Scheme.{0}) (πH : H ⟶ Spec (CommRingCat.of B))
    (ptH : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)),
      FramedPolarisedAbelianScheme g N n S → SchemeHomOver s πH)
    (hH : FramedPolarisedAbelianScheme.IsFineModuli g N n H πH ptH)
    (hsep : IsSeparated πH) (hqc : QuasiCompact πH) (hfp : LocallyOfFinitePresentation πH)
    (hAF : ∀ F : Finset H, ∃ U : H.Opens, IsAffineOpen U ∧ ∀ x ∈ F, x ∈ U)
    (hQP : (∃ (qpm : ℕ) (qpι : H ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (qpm + 1)) B)), IsImmersion qpι ∧ qpι ≫ ProjSpace.π B qpm = πH))
    (Θ : ∀ (S : Type) [CommRing S], FramedPolarisedAbelianScheme g N n S → Prop)
    (HΘ : Scheme.{0}) (ι : HΘ ⟶ H) (hι : IsClosedImmersion ι) (hιfp : LocallyOfFinitePresentation ι)
    (hΘ : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B))
      (X : FramedPolarisedAbelianScheme g N n S),
      Θ S X ↔ ∃ y : Spec (CommRingCat.of S) ⟶ HΘ, y ≫ ι = (ptH S s X).1) :
    ∃ (ptΘ : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B))
        (X : FramedPolarisedAbelianScheme g N n S), Θ S X → SchemeHomOver s (ι ≫ πH)),
      (∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B))
        (X : FramedPolarisedAbelianScheme g N n S) (hX : Θ S X), (ptΘ S s X hX).1 ≫ ι = (ptH S s X).1) ∧
      (∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B))
        (X X' : FramedPolarisedAbelianScheme g N n S) (hX : Θ S X) (hX' : Θ S X'),
        FramedPolarisedAbelianScheme.Iso X X' → ptΘ S s X hX = ptΘ S s X' hX') ∧
      (∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
        (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)) (s' : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of B)),
        Spec.map (CommRingCat.ofHom φ) ≫ s = s' →
        ∀ (X : FramedPolarisedAbelianScheme g N n S) (X' : FramedPolarisedAbelianScheme g N n S') (hX : Θ S X) (hX' : Θ S' X'),
        FramedPolarisedAbelianScheme.IsPullback φ X X' →
        (ptΘ S' s' X' hX').1 = Spec.map (CommRingCat.ofHom φ) ≫ (ptΘ S s X hX).1) ∧
      (∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)) (x : SchemeHomOver s (ι ≫ πH)),
        ∃ (X : FramedPolarisedAbelianScheme g N n S) (hX : Θ S X), ptΘ S s X hX = x) ∧
      (∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B))
        (X X' : FramedPolarisedAbelianScheme g N n S) (hX : Θ S X) (hX' : Θ S X'), ptΘ S s X hX = ptΘ S s X' hX' →
        FramedPolarisedAbelianScheme.Iso X X') ∧
      IsSeparated (ι ≫ πH) ∧ QuasiCompact (ι ≫ πH) ∧ LocallyOfFinitePresentation (ι ≫ πH) ∧
      (∀ F : Finset HΘ, ∃ U : HΘ.Opens, IsAffineOpen U ∧ ∀ x ∈ F, x ∈ U) ∧
      (∃ (qpn : ℕ) (qpι : HΘ ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (qpn + 1)) B)),
        IsImmersion qpι ∧ qpι ≫ ProjSpace.π B qpn = ι ≫ πH) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_IsFineModuli_exists_pt_of_isClosedImmersion_of_iff_exists_comp_eq.solution
end
namespace FermatProofs.S_AlgebraicGeometry_Scheme_existsUnique_hom_over_of_forall_schemeHomOver


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

universe u

namespace G2AffYonedaHom

noncomputable def specHom {A B : CommRingCat.{u}} (g : Spec A ⟶ Spec B) : (B : Type u) →+* (A : Type u) :=
  (Spec.preimage g).hom

theorem specMap_specHom {A B : CommRingCat.{u}} (g : Spec A ⟶ Spec B) :
    Spec.map (CommRingCat.ofHom (specHom g)) = g := by
  rw [specHom, CommRingCat.ofHom_hom, Spec.map_preimage]

theorem ringHom_eq_of_specMap_eq {A B : Type u} [CommRing A] [CommRing B] {φ ψ : A →+* B}
    (h : Spec.map (CommRingCat.ofHom φ) = Spec.map (CommRingCat.ofHom ψ)) : φ = ψ :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective h)

variable {R : Type u} [CommRing R] {Z₁ Z₂ : Scheme.{u}}
  (ζ₁ : Z₁ ⟶ Spec (CommRingCat.of R)) (ζ₂ : Z₂ ⟶ Spec (CommRingCat.of R))
  (e : ∀ (T : Type u) [CommRing T] (φ : R →+* T),
    SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) ζ₁ → SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) ζ₂)

def E (T : Type u) [CommRing T] (φ : R →+* T) (a : Spec (CommRingCat.of T) ⟶ Z₁)
    (ha : a ≫ ζ₁ = Spec.map (CommRingCat.ofHom φ)) : Spec (CommRingCat.of T) ⟶ Z₂ :=
  (e T φ ⟨a, ha⟩).1

theorem E_comp (T : Type u) [CommRing T] (φ : R →+* T) (a : Spec (CommRingCat.of T) ⟶ Z₁)
    (ha : a ≫ ζ₁ = Spec.map (CommRingCat.ofHom φ)) : E ζ₁ ζ₂ e T φ a ha ≫ ζ₂ = Spec.map (CommRingCat.ofHom φ) :=
  (e T φ ⟨a, ha⟩).2

theorem E_congr (T : Type u) [CommRing T] {φ φ' : R →+* T} (h : φ = φ') {a a' : Spec (CommRingCat.of T) ⟶ Z₁}
    (haa : a = a') (ha : a ≫ ζ₁ = Spec.map (CommRingCat.ofHom φ)) (ha' : a' ≫ ζ₁ = Spec.map (CommRingCat.ofHom φ')) :
    E ζ₁ ζ₂ e T φ a ha = E ζ₁ ζ₂ e T φ' a' ha' := by
  subst h haa; rfl

variable (he : ∀ (T T' : Type u) [CommRing T] [CommRing T'] (φ : R →+* T) (ψ : T →+* T')
      (x : SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) ζ₁),
      (e T' (ψ.comp φ) ⟨Spec.map (CommRingCat.ofHom ψ) ≫ x.1, by
          rw [Category.assoc, x.2, ← Spec.map_comp, ← CommRingCat.ofHom_comp]⟩).1 =
        Spec.map (CommRingCat.ofHom ψ) ≫ (e T φ x).1)

include he in
theorem E_natural (T T' : Type u) [CommRing T] [CommRing T'] (φ : R →+* T) (ψ : T →+* T')
    (a : Spec (CommRingCat.of T) ⟶ Z₁) (ha : a ≫ ζ₁ = Spec.map (CommRingCat.ofHom φ)) :
    Spec.map (CommRingCat.ofHom ψ) ≫ E ζ₁ ζ₂ e T φ a ha =
      E ζ₁ ζ₂ e T' (ψ.comp φ) (Spec.map (CommRingCat.ofHom ψ) ≫ a)
        (by rw [Category.assoc, ha, ← Spec.map_comp, ← CommRingCat.ofHom_comp]) :=
  (he T T' φ ψ ⟨a, ha⟩).symm

theorem E_eq_of_eq (T : Type u) [CommRing T] (φ φ' : R →+* T) (a a' : Spec (CommRingCat.of T) ⟶ Z₁)
    (ha : a ≫ ζ₁ = Spec.map (CommRingCat.ofHom φ)) (ha' : a' ≫ ζ₁ = Spec.map (CommRingCat.ofHom φ'))
    (haa : a = a') : E ζ₁ ζ₂ e T φ a ha = E ζ₁ ζ₂ e T φ' a' ha' := by
  have hφ : φ = φ' := ringHom_eq_of_specMap_eq (by rw [← ha, ← ha', haa])
  exact E_congr ζ₁ ζ₂ e T hφ haa ha ha'

noncomputable def chart (j : Z₁.affineOpenCover.I₀) :
    Spec (CommRingCat.of (Z₁.affineOpenCover.X j : Type u)) ⟶ Z₁ :=
  Z₁.affineOpenCover.f j

noncomputable def chartHom (j : Z₁.affineOpenCover.I₀) : R →+* (Z₁.affineOpenCover.X j : Type u) :=
  specHom (chart (Z₁ := Z₁) j ≫ ζ₁)

theorem chart_comp (j : Z₁.affineOpenCover.I₀) :
    chart (Z₁ := Z₁) j ≫ ζ₁ = Spec.map (CommRingCat.ofHom (chartHom ζ₁ j)) := by
  rw [chartHom, specMap_specHom]

noncomputable def piece (j : Z₁.affineOpenCover.I₀) : Spec (CommRingCat.of (Z₁.affineOpenCover.X j : Type u)) ⟶ Z₂ :=
  E ζ₁ ζ₂ e _ (chartHom ζ₁ j) (chart j) (chart_comp ζ₁ j)

include he in

theorem comp_E {B : CommRingCat.{u}} (T : Type u) [CommRing T] (φ : R →+* T)
    (a : Spec (CommRingCat.of T) ⟶ Z₁) (ha : a ≫ ζ₁ = Spec.map (CommRingCat.ofHom φ))
    (g : Spec B ⟶ Spec (CommRingCat.of T)) :
    g ≫ E ζ₁ ζ₂ e T φ a ha =
      E ζ₁ ζ₂ e (B : Type u) ((specHom g).comp φ) (g ≫ a)
        (by rw [CommRingCat.ofHom_comp, Spec.map_comp, specMap_specHom, Category.assoc, ha]) := by
  have h := E_natural ζ₁ ζ₂ e he T (B : Type u) φ (specHom g) a ha
  calc g ≫ E ζ₁ ζ₂ e T φ a ha = Spec.map (CommRingCat.ofHom (specHom g)) ≫ E ζ₁ ζ₂ e T φ a ha := by
        rw [specMap_specHom]
    _ = _ := h
    _ = _ := E_congr ζ₁ ζ₂ e _ rfl (by rw [specMap_specHom]) _ _

include he in

set_option backward.isDefEq.respectTransparency false in
theorem piece_compatible_on_overlap (i j : Z₁.affineOpenCover.I₀) :
    pullback.fst (chart (Z₁ := Z₁) i) (chart j) ≫ piece ζ₁ ζ₂ e i =
      pullback.snd (chart (Z₁ := Z₁) i) (chart j) ≫ piece ζ₁ ζ₂ e j := by
  refine (pullback (chart (Z₁ := Z₁) i) (chart j)).affineOpenCover.openCover.hom_ext _ _ fun k => ?_
  rw [← Category.assoc, ← Category.assoc, piece, piece, comp_E ζ₁ ζ₂ e he, comp_E ζ₁ ζ₂ e he]
  exact E_eq_of_eq ζ₁ ζ₂ e _ _ _ _ _ _ _ (by rw [Category.assoc, Category.assoc, pullback.condition])

include he in

noncomputable def glue : Z₁ ⟶ Z₂ :=
  Z₁.affineCover.glueMorphisms (fun j => piece ζ₁ ζ₂ e j) (fun i j => piece_compatible_on_overlap ζ₁ ζ₂ e he i j)

include he in
theorem chart_glue (j : Z₁.affineOpenCover.I₀) : chart j ≫ glue ζ₁ ζ₂ e he = piece ζ₁ ζ₂ e j :=
  Z₁.affineCover.ι_glueMorphisms _ _ j

include he in

theorem comp_glue (T : Type u) [CommRing T] (φ : R →+* T) (a : Spec (CommRingCat.of T) ⟶ Z₁)
    (ha : a ≫ ζ₁ = Spec.map (CommRingCat.ofHom φ)) :
    a ≫ glue ζ₁ ζ₂ e he = E ζ₁ ζ₂ e T φ a ha := by
  refine Scheme.Cover.hom_ext (Z₁.affineCover.pullback₁ a) _ _ fun j => ?_
  refine (pullback a (Z₁.affineCover.f j)).affineOpenCover.openCover.hom_ext _ _ fun k => ?_
  try dsimp only [Scheme.AffineOpenCover.openCover_X, Scheme.AffineOpenCover.openCover_f,
    Precoverage.ZeroHypercover.pullback₁_toPreZeroHypercover, PreZeroHypercover.pullback₁_X,
    PreZeroHypercover.pullback₁_f]
  let g₁ : Spec ((pullback a (Z₁.affineCover.f j)).affineOpenCover.X k) ⟶ Spec (CommRingCat.of T) :=
    (pullback a (Z₁.affineCover.f j)).affineOpenCover.f k ≫ pullback.fst a (Z₁.affineCover.f j)
  let g₂ : Spec ((pullback a (Z₁.affineCover.f j)).affineOpenCover.X k) ⟶
      Spec (CommRingCat.of (Z₁.affineOpenCover.X j : Type u)) :=
    (pullback a (Z₁.affineCover.f j)).affineOpenCover.f k ≫ pullback.snd a (Z₁.affineCover.f j)
  have hg : g₁ ≫ a = g₂ ≫ chart j := by
    show ((pullback a (Z₁.affineCover.f j)).affineOpenCover.f k ≫ pullback.fst a (Z₁.affineCover.f j)) ≫ a =
      ((pullback a (Z₁.affineCover.f j)).affineOpenCover.f k ≫ pullback.snd a (Z₁.affineCover.f j)) ≫ Z₁.affineCover.f j
    rw [Category.assoc, Category.assoc, pullback.condition]
  have h1 := comp_E ζ₁ ζ₂ e he T φ a ha g₁
  have h2 : g₂ ≫ piece ζ₁ ζ₂ e j = _ := comp_E ζ₁ ζ₂ e he _ (chartHom ζ₁ j) (chart j) (chart_comp ζ₁ j) g₂
  calc (pullback a (Z₁.affineCover.f j)).affineOpenCover.f k ≫ pullback.fst a (Z₁.affineCover.f j) ≫ a ≫ glue ζ₁ ζ₂ e he
      = g₁ ≫ a ≫ glue ζ₁ ζ₂ e he := by simp only [g₁, Category.assoc]
    _ = g₂ ≫ chart j ≫ glue ζ₁ ζ₂ e he := by rw [← Category.assoc, hg, Category.assoc]
    _ = g₂ ≫ piece ζ₁ ζ₂ e j := by rw [chart_glue ζ₁ ζ₂ e he]
    _ = _ := h2
    _ = _ := E_eq_of_eq ζ₁ ζ₂ e _ _ _ _ _ _ _ hg.symm
    _ = g₁ ≫ E ζ₁ ζ₂ e T φ a ha := h1.symm
    _ = _ := by simp only [g₁, Category.assoc]; rfl

include he in
theorem glue_comp : glue ζ₁ ζ₂ e he ≫ ζ₂ = ζ₁ := by
  refine Z₁.affineCover.hom_ext _ _ fun j => ?_
  show chart j ≫ glue ζ₁ ζ₂ e he ≫ ζ₂ = chart j ≫ ζ₁
  rw [← Category.assoc, chart_glue ζ₁ ζ₂ e he, piece, E_comp, chart_comp]

end G2AffYonedaHom

open G2AffYonedaHom in
theorem solution
    {R : Type u} [CommRing R] {Z₁ Z₂ : Scheme.{u}}
    (ζ₁ : Z₁ ⟶ Spec (CommRingCat.of R)) (ζ₂ : Z₂ ⟶ Spec (CommRingCat.of R))
    (e : ∀ (T : Type u) [CommRing T] (φ : R →+* T),
      SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) ζ₁ → SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) ζ₂)
    (he : ∀ (T T' : Type u) [CommRing T] [CommRing T'] (φ : R →+* T) (ψ : T →+* T')
      (x : SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) ζ₁),
      (e T' (ψ.comp φ) ⟨Spec.map (CommRingCat.ofHom ψ) ≫ x.1, by
          rw [Category.assoc, x.2, ← Spec.map_comp, ← CommRingCat.ofHom_comp]⟩).1 =
        Spec.map (CommRingCat.ofHom ψ) ≫ (e T φ x).1) :
    ∃ ε : Z₁ ⟶ Z₂, ε ≫ ζ₂ = ζ₁ ∧
      (∀ (T : Type u) [CommRing T] (φ : R →+* T) (x : SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) ζ₁),
        x.1 ≫ ε = (e T φ x).1) ∧
      ∀ ε' : Z₁ ⟶ Z₂, (∀ (T : Type u) [CommRing T] (φ : R →+* T) (x : SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) ζ₁),
        x.1 ≫ ε' = (e T φ x).1) → ε' = ε := by
  classical
  have h12 : ∀ (T : Type u) [CommRing T] (φ : R →+* T) (x : SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) ζ₁),
      x.1 ≫ glue ζ₁ ζ₂ e he = (e T φ x).1 := fun T _ φ x => comp_glue ζ₁ ζ₂ e he T φ x.1 x.2
  refine ⟨glue ζ₁ ζ₂ e he, glue_comp ζ₁ ζ₂ e he, h12, fun ε' hε' => ?_⟩
  refine Z₁.affineCover.hom_ext _ _ fun j => ?_
  show chart j ≫ ε' = chart j ≫ glue ζ₁ ζ₂ e he
  rw [hε' _ (chartHom ζ₁ j) ⟨chart j, chart_comp ζ₁ j⟩, h12 _ (chartHom ζ₁ j) ⟨chart j, chart_comp ζ₁ j⟩]
end S_AlgebraicGeometry_Scheme_existsUnique_hom_over_of_forall_schemeHomOver
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

universe u

theorem AlgebraicGeometry.Scheme.existsUnique_hom_over_of_forall_schemeHomOver
    {R : Type u} [CommRing R] {Z₁ Z₂ : Scheme.{u}}
    (ζ₁ : Z₁ ⟶ Spec (CommRingCat.of R)) (ζ₂ : Z₂ ⟶ Spec (CommRingCat.of R))
    (e : ∀ (T : Type u) [CommRing T] (φ : R →+* T),
      SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) ζ₁ → SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) ζ₂)
    (he : ∀ (T T' : Type u) [CommRing T] [CommRing T'] (φ : R →+* T) (ψ : T →+* T')
      (x : SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) ζ₁),
      (e T' (ψ.comp φ) ⟨Spec.map (CommRingCat.ofHom ψ) ≫ x.1, by
          rw [Category.assoc, x.2, ← Spec.map_comp, ← CommRingCat.ofHom_comp]⟩).1 =
        Spec.map (CommRingCat.ofHom ψ) ≫ (e T φ x).1) :
    ∃ ε : Z₁ ⟶ Z₂, ε ≫ ζ₂ = ζ₁ ∧
      (∀ (T : Type u) [CommRing T] (φ : R →+* T) (x : SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) ζ₁),
        x.1 ≫ ε = (e T φ x).1) ∧
      ∀ ε' : Z₁ ⟶ Z₂, (∀ (T : Type u) [CommRing T] (φ : R →+* T) (x : SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) ζ₁),
        x.1 ≫ ε' = (e T φ x).1) → ε' = ε := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_existsUnique_hom_over_of_forall_schemeHomOver.solution
end
namespace FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_monoidHom_aut_forall_pt_act_eq_of_isFineModuli


attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

theorem solution
    (g N n : ℕ) (B : Type) [CommRing B]
    (Θ : ∀ (S : Type) [CommRing S], FramedPolarisedAbelianScheme g N n S → Prop)
    (HΘ : Scheme.{0}) (πΘ : HΘ ⟶ Spec (CommRingCat.of B)) (hsep : IsSeparated πΘ)
    (ptΘ : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B))
      (X : FramedPolarisedAbelianScheme g N n S), Θ S X → SchemeHomOver s πΘ)
    (hpt_iso : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B))
      (X X' : FramedPolarisedAbelianScheme g N n S) (hX : Θ S X) (hX' : Θ S X'),
      FramedPolarisedAbelianScheme.Iso X X' → ptΘ S s X hX = ptΘ S s X' hX')
    (hpt_pullback : ∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
      (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)) (s' : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of B)),
      Spec.map (CommRingCat.ofHom φ) ≫ s = s' →
      ∀ (X : FramedPolarisedAbelianScheme g N n S) (X' : FramedPolarisedAbelianScheme g N n S') (hX : Θ S X) (hX' : Θ S' X'),
      FramedPolarisedAbelianScheme.IsPullback φ X X' →
      (ptΘ S' s' X' hX').1 = Spec.map (CommRingCat.ofHom φ) ≫ (ptΘ S s X hX).1)
    (hpt_surjective : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)) (x : SchemeHomOver s πΘ),
      ∃ (X : FramedPolarisedAbelianScheme g N n S) (hX : Θ S X), ptΘ S s X hX = x)
    (hpt_injective : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B))
      (X X' : FramedPolarisedAbelianScheme g N n S) (hX : Θ S X) (hX' : Θ S X'), ptΘ S s X hX = ptΘ S s X' hX' →
      FramedPolarisedAbelianScheme.Iso X X')
    (Γ : Type) [Group Γ]
    (act : ∀ (S : Type) [CommRing S], (Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)) →
      Γ → FramedPolarisedAbelianScheme g N n S → FramedPolarisedAbelianScheme g N n S)
    (hact_val : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)) (γ : Γ)
      (X : FramedPolarisedAbelianScheme g N n S), (act S s γ X).toPolarisedAbelianScheme = X.toPolarisedAbelianScheme)
    (hactΘ : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)) (γ : Γ)
      (X : FramedPolarisedAbelianScheme g N n S), Θ S X → Θ S (act S s γ X))
    (hact_one : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B))
      (X : FramedPolarisedAbelianScheme g N n S), FramedPolarisedAbelianScheme.Iso (act S s 1 X) X)
    (hact_mul : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)) (γ γ' : Γ)
      (X : FramedPolarisedAbelianScheme g N n S),
      FramedPolarisedAbelianScheme.Iso (act S s (γ * γ') X) (act S s γ (act S s γ' X)))
    (hact_iso : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)) (γ : Γ)
      (X X' : FramedPolarisedAbelianScheme g N n S),
      FramedPolarisedAbelianScheme.Iso X X' → FramedPolarisedAbelianScheme.Iso (act S s γ X) (act S s γ X'))
    (hact_bc : ∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
      (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)) (s' : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of B)),
      Spec.map (CommRingCat.ofHom φ) ≫ s = s' →
      ∀ (γ : Γ) (X : FramedPolarisedAbelianScheme g N n S) (X' : FramedPolarisedAbelianScheme g N n S'),
      FramedPolarisedAbelianScheme.IsPullback φ X X' → FramedPolarisedAbelianScheme.IsPullback φ (act S s γ X) (act S' s' γ X'))
    (hΘiso : ∀ (S : Type) [CommRing S] (X X' : FramedPolarisedAbelianScheme g N n S),
      FramedPolarisedAbelianScheme.Iso X X' → Θ S X → Θ S X')
    (hΘbc : ∀ (S S' : Type) [CommRing S] [CommRing S'] (_s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)) (φ : S →+* S')
      (X : FramedPolarisedAbelianScheme g N n S) (X' : FramedPolarisedAbelianScheme g N n S'),
      FramedPolarisedAbelianScheme.IsPullback φ X X' → Θ S X → Θ S' X')
    (hΘBC : ∀ {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S') (X : FramedPolarisedAbelianScheme g N n S),
      ∃ X' : FramedPolarisedAbelianScheme g N n S', FramedPolarisedAbelianScheme.IsPullback φ X X') :
    ∃ ρ : Γ →* Aut HΘ, (∀ γ : Γ, (ρ γ).hom ≫ πΘ = πΘ) ∧
      ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B))
        (γ : Γ) (X : FramedPolarisedAbelianScheme g N n S) (hX : Θ S X),
        (ptΘ S s (act S s γ X) (hactΘ S s γ X hX)).1 = (ptΘ S s X hX).1 ≫ (ρ γ).hom := by
  classical

  choose Xof hXof hptXof using hpt_surjective

  have hpt_act : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)) (γ : Γ)
      (X X' : FramedPolarisedAbelianScheme g N n S) (hX : Θ S X) (hX' : Θ S X'),
      ptΘ S s X hX = ptΘ S s X' hX' →
      ptΘ S s (act S s γ X) (hactΘ S s γ X hX) = ptΘ S s (act S s γ X') (hactΘ S s γ X' hX') := by
    intro S _ s γ X X' hX hX' h
    exact hpt_iso S s _ _ _ _ (hact_iso S s γ X X' (hpt_injective S s X X' hX hX' h))

  let e : Γ → ∀ (T : Type) [CommRing T] (φ : B →+* T),
      SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) πΘ → SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) πΘ :=
    fun γ T _ φ x => ptΘ T (Spec.map (CommRingCat.ofHom φ)) (act T (Spec.map (CommRingCat.ofHom φ)) γ (Xof T (Spec.map (CommRingCat.ofHom φ)) x)) (hactΘ T (Spec.map (CommRingCat.ofHom φ)) γ _ (hXof T (Spec.map (CommRingCat.ofHom φ)) x))
  have e_def : ∀ (γ : Γ) (T : Type) [CommRing T] (φ : B →+* T) (x : SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) πΘ),
      e γ T φ x = ptΘ T (Spec.map (CommRingCat.ofHom φ)) (act T (Spec.map (CommRingCat.ofHom φ)) γ (Xof T (Spec.map (CommRingCat.ofHom φ)) x)) (hactΘ T (Spec.map (CommRingCat.ofHom φ)) γ _ (hXof T (Spec.map (CommRingCat.ofHom φ)) x)) :=
    fun _ _ _ _ _ => rfl

  have e_spec : ∀ (γ : Γ) (T : Type) [CommRing T] (φ : B →+* T) (X : FramedPolarisedAbelianScheme g N n T) (hX : Θ T X),
      e γ T φ (ptΘ T (Spec.map (CommRingCat.ofHom φ)) X hX) = ptΘ T (Spec.map (CommRingCat.ofHom φ)) (act T (Spec.map (CommRingCat.ofHom φ)) γ X) (hactΘ T (Spec.map (CommRingCat.ofHom φ)) γ X hX) := by
    intro γ T _ φ X hX
    rw [e_def]
    exact hpt_act T (Spec.map (CommRingCat.ofHom φ)) γ _ _ _ _ (hptXof T (Spec.map (CommRingCat.ofHom φ)) (ptΘ T (Spec.map (CommRingCat.ofHom φ)) X hX))

  have e_nat : ∀ (γ : Γ) (T T' : Type) [CommRing T] [CommRing T'] (φ : B →+* T) (ψ : T →+* T')
      (x : SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) πΘ),
      (e γ T' (ψ.comp φ) ⟨Spec.map (CommRingCat.ofHom ψ) ≫ x.1, by
          rw [Category.assoc, x.2, ← Spec.map_comp, ← CommRingCat.ofHom_comp]⟩).1 =
        Spec.map (CommRingCat.ofHom ψ) ≫ (e γ T φ x).1 := by
    intro γ T T' _ _ φ ψ x
    have hs : Spec.map (CommRingCat.ofHom ψ) ≫ Spec.map (CommRingCat.ofHom φ) = Spec.map (CommRingCat.ofHom (ψ.comp φ)) := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have hX : Θ T (Xof T (Spec.map (CommRingCat.ofHom φ)) x) := hXof T (Spec.map (CommRingCat.ofHom φ)) x
    have hptX : ptΘ T (Spec.map (CommRingCat.ofHom φ)) (Xof T (Spec.map (CommRingCat.ofHom φ)) x) hX = x := hptXof T (Spec.map (CommRingCat.ofHom φ)) x
    obtain ⟨X'', hX''pb⟩ := hΘBC ψ (Xof T (Spec.map (CommRingCat.ofHom φ)) x)
    have hX'' : Θ T' X'' := hΘbc T T' (Spec.map (CommRingCat.ofHom φ)) ψ (Xof T (Spec.map (CommRingCat.ofHom φ)) x) X'' hX''pb hX
    have hptX'' : (ptΘ T' (Spec.map (CommRingCat.ofHom (ψ.comp φ))) X'' hX'').1 = Spec.map (CommRingCat.ofHom ψ) ≫ x.1 := by
      rw [hpt_pullback T T' ψ (Spec.map (CommRingCat.ofHom φ)) (Spec.map (CommRingCat.ofHom (ψ.comp φ))) hs (Xof T (Spec.map (CommRingCat.ofHom φ)) x) X'' hX hX'' hX''pb, hptX]
    have hpteq : ptΘ T' (Spec.map (CommRingCat.ofHom (ψ.comp φ))) X'' hX'' =
        ⟨Spec.map (CommRingCat.ofHom ψ) ≫ x.1, by rw [Category.assoc, x.2, ← Spec.map_comp, ← CommRingCat.ofHom_comp]⟩ :=
      Subtype.ext hptX''
    rw [← hpteq, e_spec]

    have hact'' := hact_bc T T' ψ (Spec.map (CommRingCat.ofHom φ)) (Spec.map (CommRingCat.ofHom (ψ.comp φ))) hs γ (Xof T (Spec.map (CommRingCat.ofHom φ)) x) X'' hX''pb
    rw [hpt_pullback T T' ψ (Spec.map (CommRingCat.ofHom φ)) (Spec.map (CommRingCat.ofHom (ψ.comp φ))) hs (act T (Spec.map (CommRingCat.ofHom φ)) γ (Xof T (Spec.map (CommRingCat.ofHom φ)) x)) (act T' (Spec.map (CommRingCat.ofHom (ψ.comp φ))) γ X'')
      (hactΘ T (Spec.map (CommRingCat.ofHom φ)) γ _ hX) (hactΘ T' (Spec.map (CommRingCat.ofHom (ψ.comp φ))) γ X'' hX'') hact'']

  have hE := fun γ => AlgebraicGeometry.Scheme.existsUnique_hom_over_of_forall_schemeHomOver πΘ πΘ (e γ) (e_nat γ)
  choose E hEover hEpt hEuniq using hE

  have hE1 : E 1 = 𝟙 HΘ := by
    refine ((hEuniq 1) (𝟙 HΘ) ?_).symm
    intro T _ φ x
    rw [Category.comp_id, e_def,
      hpt_iso T (Spec.map (CommRingCat.ofHom φ)) _ _ (hactΘ T (Spec.map (CommRingCat.ofHom φ)) 1 _ (hXof T (Spec.map (CommRingCat.ofHom φ)) x)) (hXof T (Spec.map (CommRingCat.ofHom φ)) x) (hact_one T (Spec.map (CommRingCat.ofHom φ)) (Xof T (Spec.map (CommRingCat.ofHom φ)) x)), hptXof]

  have hEmul : ∀ γ γ' : Γ, E (γ * γ') = E γ' ≫ E γ := by
    intro γ γ'
    refine ((hEuniq (γ * γ')) (E γ' ≫ E γ) ?_).symm
    intro T _ φ x
    rw [← Category.assoc, hEpt γ' T φ x, hEpt γ T φ (e γ' T φ x), e_def γ', e_spec, e_def (γ * γ'),
      hpt_iso T (Spec.map (CommRingCat.ofHom φ)) _ _ (hactΘ T (Spec.map (CommRingCat.ofHom φ)) (γ * γ') _ (hXof T (Spec.map (CommRingCat.ofHom φ)) x)) (hactΘ T (Spec.map (CommRingCat.ofHom φ)) γ _ (hactΘ T (Spec.map (CommRingCat.ofHom φ)) γ' _ (hXof T (Spec.map (CommRingCat.ofHom φ)) x)))
        (hact_mul T (Spec.map (CommRingCat.ofHom φ)) γ γ' (Xof T (Spec.map (CommRingCat.ofHom φ)) x))]

  let ρ₀ : Γ → Aut HΘ := fun γ =>
    { hom := E γ
      inv := E γ⁻¹
      hom_inv_id := by rw [← hEmul, inv_mul_cancel, hE1]
      inv_hom_id := by rw [← hEmul, mul_inv_cancel, hE1] }
  have ρ₀_hom : ∀ γ, (ρ₀ γ).hom = E γ := fun _ => rfl
  have ρ₀_mul : ∀ γ γ' : Γ, ρ₀ (γ * γ') = ρ₀ γ * ρ₀ γ' := by
    intro γ γ'
    apply Iso.ext
    rw [Aut.Aut_mul_def, Iso.trans_hom, ρ₀_hom, ρ₀_hom, ρ₀_hom, hEmul]
  refine ⟨MonoidHom.mk' ρ₀ ρ₀_mul, fun γ => ?_, ?_⟩
  · show (ρ₀ γ).hom ≫ πΘ = πΘ
    rw [ρ₀_hom]; exact hEover γ
  · intro S _ s γ X hX
    show _ = _ ≫ (ρ₀ γ).hom
    rw [ρ₀_hom]
    obtain ⟨φ', rfl⟩ := Spec.map_surjective s
    have h := hEpt γ S φ'.hom (ptΘ S _ X hX)
    rw [e_spec] at h
    exact h.symm
end S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_monoidHom_aut_forall_pt_act_eq_of_isFineModuli
end FermatProofs
section


attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

theorem AlgebraicGeometry.FramedPolarisedAbelianScheme.exists_monoidHom_aut_forall_pt_act_eq_of_isFineModuli
    (g N n : ℕ) (B : Type) [CommRing B]
    (Θ : ∀ (S : Type) [CommRing S], FramedPolarisedAbelianScheme g N n S → Prop)
    (HΘ : Scheme.{0}) (πΘ : HΘ ⟶ Spec (CommRingCat.of B)) (hsep : IsSeparated πΘ)
    (ptΘ : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B))
      (X : FramedPolarisedAbelianScheme g N n S), Θ S X → SchemeHomOver s πΘ)
    (hpt_iso : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B))
      (X X' : FramedPolarisedAbelianScheme g N n S) (hX : Θ S X) (hX' : Θ S X'),
      FramedPolarisedAbelianScheme.Iso X X' → ptΘ S s X hX = ptΘ S s X' hX')
    (hpt_pullback : ∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
      (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)) (s' : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of B)),
      Spec.map (CommRingCat.ofHom φ) ≫ s = s' →
      ∀ (X : FramedPolarisedAbelianScheme g N n S) (X' : FramedPolarisedAbelianScheme g N n S') (hX : Θ S X) (hX' : Θ S' X'),
      FramedPolarisedAbelianScheme.IsPullback φ X X' →
      (ptΘ S' s' X' hX').1 = Spec.map (CommRingCat.ofHom φ) ≫ (ptΘ S s X hX).1)
    (hpt_surjective : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)) (x : SchemeHomOver s πΘ),
      ∃ (X : FramedPolarisedAbelianScheme g N n S) (hX : Θ S X), ptΘ S s X hX = x)
    (hpt_injective : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B))
      (X X' : FramedPolarisedAbelianScheme g N n S) (hX : Θ S X) (hX' : Θ S X'), ptΘ S s X hX = ptΘ S s X' hX' →
      FramedPolarisedAbelianScheme.Iso X X')
    (Γ : Type) [Group Γ]
    (act : ∀ (S : Type) [CommRing S], (Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)) →
      Γ → FramedPolarisedAbelianScheme g N n S → FramedPolarisedAbelianScheme g N n S)
    (hact_val : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)) (γ : Γ)
      (X : FramedPolarisedAbelianScheme g N n S), (act S s γ X).toPolarisedAbelianScheme = X.toPolarisedAbelianScheme)
    (hactΘ : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)) (γ : Γ)
      (X : FramedPolarisedAbelianScheme g N n S), Θ S X → Θ S (act S s γ X))
    (hact_one : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B))
      (X : FramedPolarisedAbelianScheme g N n S), FramedPolarisedAbelianScheme.Iso (act S s 1 X) X)
    (hact_mul : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)) (γ γ' : Γ)
      (X : FramedPolarisedAbelianScheme g N n S),
      FramedPolarisedAbelianScheme.Iso (act S s (γ * γ') X) (act S s γ (act S s γ' X)))
    (hact_iso : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)) (γ : Γ)
      (X X' : FramedPolarisedAbelianScheme g N n S),
      FramedPolarisedAbelianScheme.Iso X X' → FramedPolarisedAbelianScheme.Iso (act S s γ X) (act S s γ X'))
    (hact_bc : ∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
      (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)) (s' : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of B)),
      Spec.map (CommRingCat.ofHom φ) ≫ s = s' →
      ∀ (γ : Γ) (X : FramedPolarisedAbelianScheme g N n S) (X' : FramedPolarisedAbelianScheme g N n S'),
      FramedPolarisedAbelianScheme.IsPullback φ X X' → FramedPolarisedAbelianScheme.IsPullback φ (act S s γ X) (act S' s' γ X'))
    (hΘiso : ∀ (S : Type) [CommRing S] (X X' : FramedPolarisedAbelianScheme g N n S),
      FramedPolarisedAbelianScheme.Iso X X' → Θ S X → Θ S X')
    (hΘbc : ∀ (S S' : Type) [CommRing S] [CommRing S'] (_s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)) (φ : S →+* S')
      (X : FramedPolarisedAbelianScheme g N n S) (X' : FramedPolarisedAbelianScheme g N n S'),
      FramedPolarisedAbelianScheme.IsPullback φ X X' → Θ S X → Θ S' X')
    (hΘBC : ∀ {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S') (X : FramedPolarisedAbelianScheme g N n S),
      ∃ X' : FramedPolarisedAbelianScheme g N n S', FramedPolarisedAbelianScheme.IsPullback φ X X') :
    ∃ ρ : Γ →* Aut HΘ, (∀ γ : Γ, (ρ γ).hom ≫ πΘ = πΘ) ∧
      ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B))
        (γ : Γ) (X : FramedPolarisedAbelianScheme g N n S) (hX : Θ S X),
        (ptΘ S s (act S s γ X) (hactΘ S s γ X hX)).1 = (ptΘ S s X hX).1 ≫ (ρ γ).hom := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_monoidHom_aut_forall_pt_act_eq_of_isFineModuli.solution
end
namespace FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_thetaTypeLocally_of_isThetaAdapted


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators TensorProduct

theorem etale_self_aux (R : Type) [CommRing R] : Algebra.Etale R R where
  formallyEtale := Algebra.FormallyEtale.of_formallyUnramified_and_formallySmooth
  finitePresentation := Algebra.FinitePresentation.self R

theorem solution
    {g N n : ℕ} (δ : Fin g → ℕ) [hδ : ∀ i, NeZero (δ i)] (hδd : ∏ i, δ i = N + 1)
    (e : Fin (N + 1) ≃ ((i : Fin g) → ZMod (δ i)))
    (B : Type) [CommRing B] (ζ : B) (hζ : ζ ^ (N + 1) = 1) (hζu : ∀ j : ℕ, 0 < j → j < N + 1 → IsUnit (1 - ζ ^ j))
    (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B))
    (X : FramedPolarisedAbelianScheme g N n S) (hX : X.IsThetaAdapted δ e) :
    PolarisedAbelianScheme.ThetaTypeLocally δ S X.toPolarisedAbelianScheme := by

  let sB : B →+* S := (Spec.preimage s).hom
  have hζS : (sB ζ) ^ (N + 1) = 1 := by rw [← map_pow, hζ, map_one]
  have hζSu : ∀ j : ℕ, 0 < j → j < N + 1 → IsUnit (1 - (sB ζ) ^ j) := fun j hj hj' => by
    have h := (hζu j hj hj').map sB
    rwa [map_sub, map_one, map_pow] at h
  dsimp only [PolarisedAbelianScheme.ThetaTypeLocally]
  intro R _ _ ζR _ _
  obtain ⟨X', hX'⟩ := AlgebraicGeometry.FramedPolarisedAbelianScheme.exists_framedPolarised_isPullback (algebraMap S R) X
  refine ⟨R, inferInstance, Algebra.id R, inferInstance, etale_self_aux R, X', e, ?_,
    AlgebraicGeometry.FramedPolarisedAbelianScheme.isThetaAdapted_of_isPullback δ e (algebraMap S R) (sB ζ) hζS hζSu X X' hX' hX⟩
  rw [Algebra.algebraMap_self, RingHom.id_comp]
  obtain ⟨gA, hg, h1, h2, h3, -⟩ := hX'
  exact ⟨gA, hg, h1, h2, h3⟩
end S_AlgebraicGeometry_FramedPolarisedAbelianScheme_thetaTypeLocally_of_isThetaAdapted
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators TensorProduct

theorem AlgebraicGeometry.FramedPolarisedAbelianScheme.thetaTypeLocally_of_isThetaAdapted
    {g N n : ℕ} (δ : Fin g → ℕ) [hδ : ∀ i, NeZero (δ i)] (hδd : ∏ i, δ i = N + 1)
    (e : Fin (N + 1) ≃ ((i : Fin g) → ZMod (δ i)))
    (B : Type) [CommRing B] (ζ : B) (hζ : ζ ^ (N + 1) = 1) (hζu : ∀ j : ℕ, 0 < j → j < N + 1 → IsUnit (1 - ζ ^ j))
    (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B))
    (X : FramedPolarisedAbelianScheme g N n S) (hX : X.IsThetaAdapted δ e) :
    PolarisedAbelianScheme.ThetaTypeLocally δ S X.toPolarisedAbelianScheme := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_thetaTypeLocally_of_isThetaAdapted.solution
end
namespace FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_reframe_perm


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped BigOperators

attribute [local instance] MvPolynomial.gradedAlgebra

theorem solution
    {g N n : ℕ} {S : Type} [CommRing S] (X : FramedPolarisedAbelianScheme g N n S) (π : Fin (N + 1) ≃ Fin (N + 1)) :
    ∃ F' : Scheme.Modules.ProjPresentation X.pol X.f N,
      IsClosedImmersion F'.toProj ∧ Scheme.Modules.IsSectionBasis X.f X.pol F'.σ ∧ ∀ i, F'.σ i = X.frame.σ (π i) := by
  classical

  have hmul : ∀ (α β : Fin (N + 1) ≃ Fin (N + 1)),
      ((α.toPEquiv.toMatrix : Matrix (Fin (N + 1)) (Fin (N + 1)) S) * β.toPEquiv.toMatrix) = (α.trans β).toPEquiv.toMatrix := by
    intro α β
    rw [← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans]
  have hU : IsUnit (π.toPEquiv.toMatrix : Matrix (Fin (N + 1)) (Fin (N + 1)) S) :=
    ⟨⟨π.toPEquiv.toMatrix, π.symm.toPEquiv.toMatrix,
      by rw [hmul, Equiv.self_trans_symm, Equiv.toPEquiv_refl, PEquiv.toMatrix_refl],
      by rw [hmul, Equiv.symm_trans_self, Equiv.toPEquiv_refl, PEquiv.toMatrix_refl]⟩, rfl⟩
  obtain ⟨X', P', h₁, h₂, -, hσ⟩ :=
    AlgebraicGeometry.FramedPolarisedAbelianScheme.exists_isChangeOfFrame X (π.toPEquiv.toMatrix) hU
  refine ⟨P', h₁, h₂, fun i => ?_⟩
  rw [hσ i, Finset.sum_eq_single (π i)]
  · rw [PEquiv.toMatrix_apply, ite_eq_left (by simp), map_one, map_one, one_smul]
  · intro j _ hj
    rw [PEquiv.toMatrix_apply, ite_eq_right (by simpa [eq_comm] using hj), map_zero, map_zero, zero_smul]
  · intro h
    exact absurd (Finset.mem_univ _) h
end S_AlgebraicGeometry_FramedPolarisedAbelianScheme_reframe_perm
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped BigOperators

attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.FramedPolarisedAbelianScheme.reframe_perm
    {g N n : ℕ} {S : Type} [CommRing S] (X : FramedPolarisedAbelianScheme g N n S) (π : Fin (N + 1) ≃ Fin (N + 1)) :
    ∃ F' : Scheme.Modules.ProjPresentation X.pol X.f N,
      IsClosedImmersion F'.toProj ∧ Scheme.Modules.IsSectionBasis X.f X.pol F'.σ ∧ ∀ i, F'.σ i = X.frame.σ (π i) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_reframe_perm.solution
end
namespace FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_faithfullyFlat_isThetaAdapted_isPullback_of_thetaTypeLocally


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators TensorProduct

theorem solution
    {g N n : ℕ} (δ : Fin g → ℕ) [hδ : ∀ i, NeZero (δ i)] (hδd : ∏ i, δ i = N + 1)
    (e : Fin (N + 1) ≃ ((i : Fin g) → ZMod (δ i)))
    (B : Type) [CommRing B] (ζ : B) (hζ : ζ ^ (N + 1) = 1) (hζu : ∀ j : ℕ, 0 < j → j < N + 1 → IsUnit (1 - ζ ^ j))
    (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B))
    (u : PolarisedAbelianScheme g (N + 1) n S) (hu : PolarisedAbelianScheme.ThetaTypeLocally δ S u) :
    ∃ (S' : Type) (_ : CommRing S') (_ : Algebra S S'), Module.FaithfullyFlat S S' ∧
      ∃ X' : FramedPolarisedAbelianScheme g N n S', X'.IsThetaAdapted δ e ∧
        PolarisedAbelianScheme.IsPullback (algebraMap S S') u X'.toPolarisedAbelianScheme := by

  let sB : B →+* S := (Spec.preimage s).hom
  have hζS : (sB ζ) ^ (N + 1) = 1 := by rw [← map_pow, hζ, map_one]
  have hζSu : ∀ j : ℕ, 0 < j → j < N + 1 → IsUnit (1 - (sB ζ) ^ j) := fun j hj hj' => by
    have h := (hζu j hj hj').map sB
    rwa [map_sub, map_one, map_pow] at h

  dsimp only [PolarisedAbelianScheme.ThetaTypeLocally] at hu
  obtain ⟨R', _, _, hff, -, X'', e', hpb, hadapt⟩ := hu S (sB ζ) hζS hζSu
  rw [Algebra.algebraMap_self, RingHom.comp_id] at hpb

  obtain ⟨F', hF'ci, hF'b, hF'σ⟩ := AlgebraicGeometry.FramedPolarisedAbelianScheme.reframe_perm X'' (e.trans e'.symm)
  obtain ⟨F, hF⟩ := hadapt
  refine ⟨R', inferInstance, inferInstance, hff,
    { toPolarisedAbelianScheme := X''.toPolarisedAbelianScheme, frame := F', frame_isClosedImmersion := hF'ci,
      frame_basis := hF'b }, ⟨F, fun i => ?_⟩, hpb⟩
  show F.σ (e i) = Scheme.Modules.pullbackLocalSection _ (F'.σ i)
  rw [hF'σ i]
  have h := hF ((e.trans e'.symm) i)
  rw [Equiv.trans_apply, Equiv.apply_symm_apply] at h
  exact h
end S_AlgebraicGeometry_PolarisedAbelianScheme_exists_faithfullyFlat_isThetaAdapted_isPullback_of_thetaTypeLocally
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators TensorProduct

theorem AlgebraicGeometry.PolarisedAbelianScheme.exists_faithfullyFlat_isThetaAdapted_isPullback_of_thetaTypeLocally
    {g N n : ℕ} (δ : Fin g → ℕ) [hδ : ∀ i, NeZero (δ i)] (hδd : ∏ i, δ i = N + 1)
    (e : Fin (N + 1) ≃ ((i : Fin g) → ZMod (δ i)))
    (B : Type) [CommRing B] (ζ : B) (hζ : ζ ^ (N + 1) = 1) (hζu : ∀ j : ℕ, 0 < j → j < N + 1 → IsUnit (1 - ζ ^ j))
    (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B))
    (u : PolarisedAbelianScheme g (N + 1) n S) (hu : PolarisedAbelianScheme.ThetaTypeLocally δ S u) :
    ∃ (S' : Type) (_ : CommRing S') (_ : Algebra S S'), Module.FaithfullyFlat S S' ∧
      ∃ X' : FramedPolarisedAbelianScheme g N n S', X'.IsThetaAdapted δ e ∧
        PolarisedAbelianScheme.IsPullback (algebraMap S S') u X'.toPolarisedAbelianScheme := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_faithfullyFlat_isThetaAdapted_isPullback_of_thetaTypeLocally.solution
end

namespace FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_glue_and_iso_of_iso_localizationAway_of_three_le


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped TensorProduct

theorem solution
    {g d n : ℕ} (hn : 3 ≤ n) {S : Type} [CommRing S] (hn' : IsUnit ((n : ℕ) : S))
    {k : ℕ} (r : Fin k → S) (hr : Ideal.span (Set.range r) = ⊤)
    (B : Fin k → Type) [∀ i, CommRing (B i)] [∀ i, Algebra S (B i)] [∀ i, IsLocalization.Away (r i) (B i)] :
    (∀ (u : ∀ i, PolarisedAbelianScheme g d n (B i)),
      (∀ (i j : Fin k) (C : Type) [CommRing C] [Algebra S C] [IsLocalization.Away (r i * r j) C]
          (ρ₁ : B i →ₐ[S] C) (ρ₂ : B j →ₐ[S] C) (v₁ v₂ : PolarisedAbelianScheme g d n C),
          PolarisedAbelianScheme.IsPullback ρ₁.toRingHom (u i) v₁ →
          PolarisedAbelianScheme.IsPullback ρ₂.toRingHom (u j) v₂ →
          PolarisedAbelianScheme.Iso v₁ v₂) →
      ∃ u₀ : PolarisedAbelianScheme g d n S, ∀ (i : Fin k) (v : PolarisedAbelianScheme g d n (B i)),
        PolarisedAbelianScheme.IsPullback (algebraMap S (B i)) u₀ v → PolarisedAbelianScheme.Iso v (u i)) ∧
    (∀ (u₀ u₀' : PolarisedAbelianScheme g d n S),
      (∀ (i : Fin k) (v v' : PolarisedAbelianScheme g d n (B i)),
        PolarisedAbelianScheme.IsPullback (algebraMap S (B i)) u₀ v →
        PolarisedAbelianScheme.IsPullback (algebraMap S (B i)) u₀' v' →
        PolarisedAbelianScheme.Iso v v') →
      PolarisedAbelianScheme.Iso u₀ u₀') :=
  ⟨fun u hu =>
      AlgebraicGeometry.PolarisedAbelianScheme.exists_forall_isPullback_iso_of_forall_iso_localizationAway_of_three_le
        hn hn' r hr B u hu,
    fun u₀ u₀' h =>
      AlgebraicGeometry.PolarisedAbelianScheme.iso_of_forall_isPullback_iso_of_three_le hn hn' r hr B u₀ u₀' h⟩
end S_AlgebraicGeometry_PolarisedAbelianScheme_exists_glue_and_iso_of_iso_localizationAway_of_three_le
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped TensorProduct

theorem AlgebraicGeometry.PolarisedAbelianScheme.exists_glue_and_iso_of_iso_localizationAway_of_three_le
    {g d n : ℕ} (hn : 3 ≤ n) {S : Type} [CommRing S] (hn' : IsUnit ((n : ℕ) : S))
    {k : ℕ} (r : Fin k → S) (hr : Ideal.span (Set.range r) = ⊤)
    (B : Fin k → Type) [∀ i, CommRing (B i)] [∀ i, Algebra S (B i)] [∀ i, IsLocalization.Away (r i) (B i)] :
    (∀ (u : ∀ i, PolarisedAbelianScheme g d n (B i)),
      (∀ (i j : Fin k) (C : Type) [CommRing C] [Algebra S C] [IsLocalization.Away (r i * r j) C]
          (ρ₁ : B i →ₐ[S] C) (ρ₂ : B j →ₐ[S] C) (v₁ v₂ : PolarisedAbelianScheme g d n C),
          PolarisedAbelianScheme.IsPullback ρ₁.toRingHom (u i) v₁ →
          PolarisedAbelianScheme.IsPullback ρ₂.toRingHom (u j) v₂ →
          PolarisedAbelianScheme.Iso v₁ v₂) →
      ∃ u₀ : PolarisedAbelianScheme g d n S, ∀ (i : Fin k) (v : PolarisedAbelianScheme g d n (B i)),
        PolarisedAbelianScheme.IsPullback (algebraMap S (B i)) u₀ v → PolarisedAbelianScheme.Iso v (u i)) ∧
    (∀ (u₀ u₀' : PolarisedAbelianScheme g d n S),
      (∀ (i : Fin k) (v v' : PolarisedAbelianScheme g d n (B i)),
        PolarisedAbelianScheme.IsPullback (algebraMap S (B i)) u₀ v →
        PolarisedAbelianScheme.IsPullback (algebraMap S (B i)) u₀' v' →
        PolarisedAbelianScheme.Iso v v') →
      PolarisedAbelianScheme.Iso u₀ u₀') := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_glue_and_iso_of_iso_localizationAway_of_three_le.solution
end
namespace FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_Satisfying_exists_isFineModuli_thetaTypeLocally_of_isFineModuli_framed_thetaCore


attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators TensorProduct

theorem solution
    (g N n : ℕ) (δ : Fin g → ℕ) [hδ : ∀ i, NeZero (δ i)] (hδd : ∏ i, δ i = N + 1)
    (e : Fin (N + 1) ≃ ((i : Fin g) → ZMod (δ i)))
    (hn : 3 ≤ n) (B : Type) [CommRing B] (hn' : IsUnit ((n : ℕ) : B)) (hd : IsUnit ((N + 1 : ℕ) : B))
    (ζ : B) (hζ : ζ ^ (N + 1) = 1) (hζu : ∀ j : ℕ, 0 < j → j < N + 1 → IsUnit (1 - ζ ^ j))
    (H : Scheme.{0}) (πH : H ⟶ Spec (CommRingCat.of B))
    (ptH : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)),
      FramedPolarisedAbelianScheme g N n S → SchemeHomOver s πH)
    (hH : FramedPolarisedAbelianScheme.IsFineModuli g N n H πH ptH)
    (hsep : IsSeparated πH) (hqc : QuasiCompact πH) (hfp : LocallyOfFinitePresentation πH)
    (hAF : ∀ F : Finset H, ∃ U : H.Opens, IsAffineOpen U ∧ ∀ x ∈ F, x ∈ U)
    (hQP : (∃ (qpm : ℕ) (qpι : H ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (qpm + 1)) B)), IsImmersion qpι ∧ qpι ≫ ProjSpace.π B qpm = πH))
    (hyp115 : ∃ (Hθ : Scheme.{0}) (ι : Hθ ⟶ H), IsClosedImmersion ι ∧ LocallyOfFinitePresentation ι ∧
        ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B))
          (X : FramedPolarisedAbelianScheme g N n S),
          X.IsThetaAdapted δ e ↔ ∃ y : Spec (CommRingCat.of S) ⟶ Hθ, y ≫ ι = (ptH S s X).1)
    (hTORSOR : ∃ (Γ : Type) (_ : Group Γ) (_ : Fintype Γ)
        (act : ∀ (S : Type) [CommRing S], (Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)) → Γ →
          FramedPolarisedAbelianScheme g N n S → FramedPolarisedAbelianScheme g N n S),
        (∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)) (γ : Γ)
            (X : FramedPolarisedAbelianScheme g N n S),
            (act S s γ X).toPolarisedAbelianScheme = X.toPolarisedAbelianScheme) ∧
        (∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)) (γ : Γ)
            (X : FramedPolarisedAbelianScheme g N n S),
            X.IsThetaAdapted δ e → (act S s γ X).IsThetaAdapted δ e) ∧
        (∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B))
            (X : FramedPolarisedAbelianScheme g N n S),
            FramedPolarisedAbelianScheme.Iso (act S s 1 X) X) ∧
        (∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)) (γ γ' : Γ)
            (X : FramedPolarisedAbelianScheme g N n S),
            FramedPolarisedAbelianScheme.Iso (act S s (γ * γ') X) (act S s γ (act S s γ' X))) ∧
        (∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)) (γ : Γ)
            (X X' : FramedPolarisedAbelianScheme g N n S),
            FramedPolarisedAbelianScheme.Iso X X' → FramedPolarisedAbelianScheme.Iso (act S s γ X) (act S s γ X')) ∧
        (∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
            (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)) (s' : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of B)),
            Spec.map (CommRingCat.ofHom φ) ≫ s = s' →
            ∀ (γ : Γ) (X : FramedPolarisedAbelianScheme g N n S) (X' : FramedPolarisedAbelianScheme g N n S'),
            FramedPolarisedAbelianScheme.IsPullback φ X X' → FramedPolarisedAbelianScheme.IsPullback φ (act S s γ X) (act S' s' γ X')) ∧
        (∀ (S : Type) [CommRing S] [Nontrivial S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)) (γ : Γ)
            (X : FramedPolarisedAbelianScheme g N n S),
            X.IsThetaAdapted δ e → FramedPolarisedAbelianScheme.Iso (act S s γ X) X → γ = 1) ∧
        (∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B))
            (X X' : FramedPolarisedAbelianScheme g N n S),
            X.IsThetaAdapted δ e → X'.IsThetaAdapted δ e →
            PolarisedAbelianScheme.Iso X.toPolarisedAbelianScheme X'.toPolarisedAbelianScheme →
            ∃ (m : ℕ) (r : Fin m → S), Ideal.span (Set.range r) = ⊤ ∧ ∀ (j : Fin m)
              (Y Y' : FramedPolarisedAbelianScheme g N n (Localization.Away (r j))),
              FramedPolarisedAbelianScheme.IsPullback (algebraMap S (Localization.Away (r j))) X Y →
              FramedPolarisedAbelianScheme.IsPullback (algebraMap S (Localization.Away (r j))) X' Y' →
              ∃ γ : Γ, FramedPolarisedAbelianScheme.Iso
                (act (Localization.Away (r j)) (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (r j)))) ≫ s) γ Y) Y')) :
    ∃ (M : Scheme.{0}) (πM : M ⟶ Spec (CommRingCat.of B))
      (pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)),
        PolarisedAbelianScheme.Satisfying g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S → SchemeHomOver s πM),
      PolarisedAbelianScheme.Satisfying.IsFineModuli g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) M πM pt ∧
      IsSeparated πM ∧ QuasiCompact πM ∧ LocallyOfFinitePresentation πM ∧
      (∀ F : Finset M, ∃ U : M.Opens, IsAffineOpen U ∧ ∀ x ∈ F, x ∈ U) ∧
      (∃ (qpn : ℕ) (qpι : M ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (qpn + 1)) B)),
        IsImmersion qpι ∧ qpι ≫ ProjSpace.π B qpn = πM) := by
  classical
  obtain ⟨Hθ, ι, hιci, hιfp, hιpts⟩ := hyp115
  obtain ⟨Γ, instG, instF, act, hact_val, hactΘ, hact_one, hact_mul, hact_iso, hact_bc, hfree, htrans⟩ := hTORSOR

  obtain ⟨ptΘ, hptι, hpt_iso, hpt_pb, hpt_surj, hpt_inj, hsepΘ, hqcΘ, hfpΘ, hAFΘ, hQPΘ⟩ :=
    AlgebraicGeometry.FramedPolarisedAbelianScheme.IsFineModuli.exists_pt_of_isClosedImmersion_of_iff_exists_comp_eq g N n B H πH ptH hH hsep hqc hfp hAF hQP
      (fun S _ X => X.IsThetaAdapted δ e) Hθ ι hιci hιfp hιpts

  have hΘiso : ∀ (S : Type) [CommRing S] (X X' : FramedPolarisedAbelianScheme g N n S),
      FramedPolarisedAbelianScheme.Iso X X' → X.IsThetaAdapted δ e → X'.IsThetaAdapted δ e :=
    fun S _ X X' h hX => AlgebraicGeometry.FramedPolarisedAbelianScheme.isThetaAdapted_of_iso δ e X X' h hX
  have hΘbc : ∀ (S S' : Type) [CommRing S] [CommRing S'] (_s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)) (φ : S →+* S')
      (X : FramedPolarisedAbelianScheme g N n S) (X' : FramedPolarisedAbelianScheme g N n S'),
      FramedPolarisedAbelianScheme.IsPullback φ X X' → X.IsThetaAdapted δ e → X'.IsThetaAdapted δ e := by
    intro S S' _ _ s φ X X' h hX
    let ψ : B →+* S :=
      ((Scheme.ΓSpecIso (CommRingCat.of B)).inv ≫ s.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of S)).hom).hom
    refine AlgebraicGeometry.FramedPolarisedAbelianScheme.isThetaAdapted_of_isPullback δ e φ (ψ ζ) ?_ ?_ X X' h hX
    · rw [← map_pow, hζ, map_one]
    · intro j hj hj'
      rw [← map_pow, ← map_one ψ, ← map_sub]
      exact (hζu j hj hj').map ψ
  have hΘBC : ∀ {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S') (X : FramedPolarisedAbelianScheme g N n S),
      ∃ X' : FramedPolarisedAbelianScheme g N n S', FramedPolarisedAbelianScheme.IsPullback φ X X' :=
    fun φ X => AlgebraicGeometry.FramedPolarisedAbelianScheme.exists_framedPolarised_isPullback φ X

  obtain ⟨ρ, hρ, hact_pt⟩ := AlgebraicGeometry.FramedPolarisedAbelianScheme.exists_monoidHom_aut_forall_pt_act_eq_of_isFineModuli g N n B
    (fun S _ X => X.IsThetaAdapted δ e) Hθ (ι ≫ πH) hsepΘ ptΘ hpt_iso hpt_pb hpt_surj hpt_inj
    Γ act hact_val hactΘ hact_one hact_mul hact_iso hact_bc hΘiso hΘbc hΘBC

  obtain ⟨M, πM, pt, q, hq, ⟨hFM, hsepM, hqcM, hfpM, hAFM⟩, hqπ, hqfin, hqflat, hqsurj, hqfib, hqinj, hqrange, hqdesc⟩ :=
    AlgebraicGeometry.PolarisedAbelianScheme.Satisfying.exists_isFineModuli_of_isFineModuli_framed_of_finite_free_transitive_of_three_le g N n hn B hn'
      (PolarisedAbelianScheme.ThetaTypeLocally δ)
      (fun S S' _ _ φ u u' h hu => AlgebraicGeometry.PolarisedAbelianScheme.thetaTypeLocally_of_isPullback δ φ u u' h hu)
      (fun S S' _ _ _ _ _ u u' h hu' => AlgebraicGeometry.PolarisedAbelianScheme.thetaTypeLocally_of_isPullback_of_faithfullyFlat_etale δ S' u u' h hu')
      @AlgebraicGeometry.PolarisedAbelianScheme.exists_glue_and_iso_of_iso_localizationAway_of_three_le
      @AlgebraicGeometry.PolarisedAbelianScheme.exists_descent_and_iso_of_faithfullyFlat_of_three_le
      (fun φ u => AlgebraicGeometry.PolarisedAbelianScheme.exists_isPullback φ u)
      (fun S _ X => X.IsThetaAdapted δ e)
      (fun S _ s X hX => AlgebraicGeometry.FramedPolarisedAbelianScheme.thetaTypeLocally_of_isThetaAdapted δ hδd e B ζ hζ hζu S s X hX)
      hΘiso hΘbc hΘBC Hθ (ι ≫ πH) ptΘ hpt_iso hpt_pb hpt_surj hpt_inj hsepΘ hqcΘ hfpΘ hAFΘ
      Γ ρ hρ act hactΘ hact_val hact_pt hfree htrans
      (fun S _ s u hu => AlgebraicGeometry.PolarisedAbelianScheme.exists_faithfullyFlat_isThetaAdapted_isPullback_of_thetaTypeLocally δ hδd e B ζ hζ hζu S s u hu)

  have : IsFinite q := hqfin
  obtain ⟨qpn, qpι', hqpι, hqpπ⟩ := AlgebraicGeometry.Scheme.exists_isImmersion_proj_of_isIntegralHom_of_quotient_of_finite_of_isImmersion_proj B Hθ M (ι ≫ πH) πM hQPΘ Γ ρ hρ q hq hqπ
    inferInstance inferInstance hqsurj hqfib hqinj hqrange hqdesc hsepM hqcM hfpM
  exact ⟨M, πM, pt, hFM, hsepM, hqcM, hfpM, hAFM, qpn, qpι', hqpι, hqpπ⟩
end S_AlgebraicGeometry_PolarisedAbelianScheme_Satisfying_exists_isFineModuli_thetaTypeLocally_of_isFineModuli_framed_thetaCore
end FermatProofs
section


attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators TensorProduct

theorem AlgebraicGeometry.PolarisedAbelianScheme.Satisfying.exists_isFineModuli_thetaTypeLocally_of_isFineModuli_framed_thetaCore
    (g N n : ℕ) (δ : Fin g → ℕ) [hδ : ∀ i, NeZero (δ i)] (hδd : ∏ i, δ i = N + 1)
    (e : Fin (N + 1) ≃ ((i : Fin g) → ZMod (δ i)))
    (hn : 3 ≤ n) (B : Type) [CommRing B] (hn' : IsUnit ((n : ℕ) : B)) (hd : IsUnit ((N + 1 : ℕ) : B))
    (ζ : B) (hζ : ζ ^ (N + 1) = 1) (hζu : ∀ j : ℕ, 0 < j → j < N + 1 → IsUnit (1 - ζ ^ j))
    (H : Scheme.{0}) (πH : H ⟶ Spec (CommRingCat.of B))
    (ptH : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)),
      FramedPolarisedAbelianScheme g N n S → SchemeHomOver s πH)
    (hH : FramedPolarisedAbelianScheme.IsFineModuli g N n H πH ptH)
    (hsep : IsSeparated πH) (hqc : QuasiCompact πH) (hfp : LocallyOfFinitePresentation πH)
    (hAF : ∀ F : Finset H, ∃ U : H.Opens, IsAffineOpen U ∧ ∀ x ∈ F, x ∈ U)
    (hQP : (∃ (qpm : ℕ) (qpι : H ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (qpm + 1)) B)), IsImmersion qpι ∧ qpι ≫ ProjSpace.π B qpm = πH))
    (hyp115 : ∃ (Hθ : Scheme.{0}) (ι : Hθ ⟶ H), IsClosedImmersion ι ∧ LocallyOfFinitePresentation ι ∧
        ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B))
          (X : FramedPolarisedAbelianScheme g N n S),
          X.IsThetaAdapted δ e ↔ ∃ y : Spec (CommRingCat.of S) ⟶ Hθ, y ≫ ι = (ptH S s X).1)
    (hTORSOR : ∃ (Γ : Type) (_ : Group Γ) (_ : Fintype Γ)
        (act : ∀ (S : Type) [CommRing S], (Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)) → Γ →
          FramedPolarisedAbelianScheme g N n S → FramedPolarisedAbelianScheme g N n S),
        (∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)) (γ : Γ)
            (X : FramedPolarisedAbelianScheme g N n S),
            (act S s γ X).toPolarisedAbelianScheme = X.toPolarisedAbelianScheme) ∧
        (∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)) (γ : Γ)
            (X : FramedPolarisedAbelianScheme g N n S),
            X.IsThetaAdapted δ e → (act S s γ X).IsThetaAdapted δ e) ∧
        (∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B))
            (X : FramedPolarisedAbelianScheme g N n S),
            FramedPolarisedAbelianScheme.Iso (act S s 1 X) X) ∧
        (∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)) (γ γ' : Γ)
            (X : FramedPolarisedAbelianScheme g N n S),
            FramedPolarisedAbelianScheme.Iso (act S s (γ * γ') X) (act S s γ (act S s γ' X))) ∧
        (∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)) (γ : Γ)
            (X X' : FramedPolarisedAbelianScheme g N n S),
            FramedPolarisedAbelianScheme.Iso X X' → FramedPolarisedAbelianScheme.Iso (act S s γ X) (act S s γ X')) ∧
        (∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
            (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)) (s' : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of B)),
            Spec.map (CommRingCat.ofHom φ) ≫ s = s' →
            ∀ (γ : Γ) (X : FramedPolarisedAbelianScheme g N n S) (X' : FramedPolarisedAbelianScheme g N n S'),
            FramedPolarisedAbelianScheme.IsPullback φ X X' → FramedPolarisedAbelianScheme.IsPullback φ (act S s γ X) (act S' s' γ X')) ∧
        (∀ (S : Type) [CommRing S] [Nontrivial S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)) (γ : Γ)
            (X : FramedPolarisedAbelianScheme g N n S),
            X.IsThetaAdapted δ e → FramedPolarisedAbelianScheme.Iso (act S s γ X) X → γ = 1) ∧
        (∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B))
            (X X' : FramedPolarisedAbelianScheme g N n S),
            X.IsThetaAdapted δ e → X'.IsThetaAdapted δ e →
            PolarisedAbelianScheme.Iso X.toPolarisedAbelianScheme X'.toPolarisedAbelianScheme →
            ∃ (m : ℕ) (r : Fin m → S), Ideal.span (Set.range r) = ⊤ ∧ ∀ (j : Fin m)
              (Y Y' : FramedPolarisedAbelianScheme g N n (Localization.Away (r j))),
              FramedPolarisedAbelianScheme.IsPullback (algebraMap S (Localization.Away (r j))) X Y →
              FramedPolarisedAbelianScheme.IsPullback (algebraMap S (Localization.Away (r j))) X' Y' →
              ∃ γ : Γ, FramedPolarisedAbelianScheme.Iso
                (act (Localization.Away (r j)) (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (r j)))) ≫ s) γ Y) Y')) :
    ∃ (M : Scheme.{0}) (πM : M ⟶ Spec (CommRingCat.of B))
      (pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)),
        PolarisedAbelianScheme.Satisfying g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S → SchemeHomOver s πM),
      PolarisedAbelianScheme.Satisfying.IsFineModuli g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) M πM pt ∧
      IsSeparated πM ∧ QuasiCompact πM ∧ LocallyOfFinitePresentation πM ∧
      (∀ F : Finset M, ∃ U : M.Opens, IsAffineOpen U ∧ ∀ x ∈ F, x ∈ U) ∧
      (∃ (qpn : ℕ) (qpι : M ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (qpn + 1)) B)),
        IsImmersion qpι ∧ qpι ≫ ProjSpace.π B qpn = πM) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_Satisfying_exists_isFineModuli_thetaTypeLocally_of_isFineModuli_framed_thetaCore.solution
end
