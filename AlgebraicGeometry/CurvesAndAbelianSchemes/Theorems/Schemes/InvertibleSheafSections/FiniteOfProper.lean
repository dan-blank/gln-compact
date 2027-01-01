import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.PolarisedAbelianScheme
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechFiniteness.LocallyTrivial
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechCohomology.GlobalSectionsEquivH0
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.OrderedAffineCover.ExistsOfCompact
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_finite_sections_of_isProper


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

theorem solution
    (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k)) [IsProper f]
    (𝓝 : X.Modules) (h𝓝 : Scheme.Modules.IsInvertible 𝓝) :
    letI : Algebra k Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ le_top).hom.toAlgebra
    letI : Module k Γ(𝓝, ⊤) := Module.compHom _ (algebraMap k Γ(X, ⊤))
    Module.Finite k Γ(𝓝, ⊤) := by
  let instA : Algebra k Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ le_top).hom.toAlgebra
  let instM : Module k Γ(𝓝, ⊤) := Module.compHom _ (algebraMap k Γ(X, ⊤))
  show Module.Finite k Γ(𝓝, ⊤)

  have : CompactSpace ↥X := QuasiCompact.compactSpace_of_compactSpace f
  obtain ⟨𝒦⟩ := AlgebraicGeometry.Scheme.OrderedAffineCover.nonempty_of_compactSpace X

  have hfin := AlgebraicGeometry.OModulePresheaf.cechFinite_ofModules_of_locallyTrivial f 𝓝
    h𝓝.exists_trivialization 𝒦

  obtain ⟨e⟩ := AlgebraicGeometry.OModulePresheaf.nonempty_sections_top_equiv_H0_ofModules f 𝓝 𝒦
  have : Module.Finite k ↥((OModulePresheaf.ofModules f 𝓝).H0 𝒦) := hfin.1
  exact Module.Finite.equiv e.symm
end S_AlgebraicGeometry_Scheme_Modules_IsInvertible_finite_sections_of_isProper
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits open AlgebraicGeometry hiding OModulePresheaf

universe u

theorem AlgebraicGeometry.Scheme.Modules.IsInvertible.finite_sections_of_isProper
    (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k)) [IsProper f]
    (𝓝 : X.Modules) (h𝓝 : Scheme.Modules.IsInvertible 𝓝) :
    letI : Algebra k Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ le_top).hom.toAlgebra
    letI : Module k Γ(𝓝, ⊤) := Module.compHom _ (algebraMap k Γ(X, ⊤))
    Module.Finite k Γ(𝓝, ⊤) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_finite_sections_of_isProper.solution
end
