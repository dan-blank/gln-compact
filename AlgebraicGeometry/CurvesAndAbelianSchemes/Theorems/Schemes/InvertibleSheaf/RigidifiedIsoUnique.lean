import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheaf.EndomorphismIsScalar
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ModulePullback.ScalarEndomorphism
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheaf.FaithfulScalarAction
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_iso_eq_of_pullback_section_map_eq_of_surjective_appTop


universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem solution
    {S : Type u} [CommRing S] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of S))
    (e : Spec (CommRingCat.of S) ⟶ A) (he : e ≫ f = 𝟙 _)
    (hΓ : Function.Surjective (f.appTop).hom)
    (L M : A.Modules) (hL : Scheme.Modules.IsInvertible L)
    (α β : L ≅ M)
    (h : (Scheme.Modules.pullback e).map α.hom = (Scheme.Modules.pullback e).map β.hom) :
    α = β := by

  set γ : L ⟶ L := α.hom ≫ β.inv with hγdef
  obtain ⟨u, hu⟩ := AlgebraicGeometry.Scheme.Modules.IsInvertible.exists_forall_app_eq_smul hL γ
  obtain ⟨s₀, hs₀⟩ := hΓ u

  have heγ : (Scheme.Modules.pullback e).map γ = 𝟙 _ := by
    rw [hγdef, CategoryTheory.Functor.map_comp, h, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
  have hes : e.appTop (f.appTop s₀) = s₀ := by
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, he, Scheme.Hom.id_appTop]
    rfl
  have hs1 : s₀ = 1 := by
    have h1 := AlgebraicGeometry.Scheme.Modules.IsInvertible.eq_one_of_forall_smul_eq (hL.pullback e) (e.appTop u)
      (fun V t => by
        rw [← AlgebraicGeometry.Scheme.Modules.pullback_map_app_eq_smul_of_forall_app_eq_smul e L u γ hu V t, heγ,
          Scheme.Modules.Hom.id_app]
        rfl)
    rwa [← hs₀, hes] at h1

  have hu1 : u = 1 := by rw [← hs₀, hs1, map_one]
  have hγ1 : γ = 𝟙 L := by
    apply Scheme.Modules.hom_ext
    intro U
    ext s
    rw [hu U s, hu1, map_one, one_smul, Scheme.Modules.Hom.id_app]
    rfl
  ext
  rw [← Category.comp_id α.hom, ← β.inv_hom_id, ← Category.assoc, ← hγdef, hγ1, Category.id_comp]
end S_AlgebraicGeometry_Scheme_Modules_IsInvertible_iso_eq_of_pullback_section_map_eq_of_surjective_appTop
end FermatProofs
section


universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.Scheme.Modules.IsInvertible.iso_eq_of_pullback_section_map_eq_of_surjective_appTop
    {S : Type u} [CommRing S] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of S))
    (e : Spec (CommRingCat.of S) ⟶ A) (he : e ≫ f = 𝟙 _)
    (hΓ : Function.Surjective (f.appTop).hom)
    (L M : A.Modules) (hL : Scheme.Modules.IsInvertible L)
    (α β : L ≅ M)
    (h : (Scheme.Modules.pullback e).map α.hom = (Scheme.Modules.pullback e).map β.hom) :
    α = β := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_iso_eq_of_pullback_section_map_eq_of_surjective_appTop.solution
end
