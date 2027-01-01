import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.RingTheory.Noetherian.Basic
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CoherentSheaves.LocallyTrivialQuasicoherent
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CoherentSheaves.LocallyTrivialCoherent
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechFiniteness.Proper
namespace FermatProofs.S_AlgebraicGeometry_OModulePresheaf_cechFinite_ofModules_of_locallyTrivial


universe u

open CategoryTheory AlgebraicGeometry

theorem solution
    {R : Type u} [CommRing R] [IsNoetherianRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R)) [IsProper π]
    (M : V.Modules)
    (htriv : ∀ x : V, ∃ (U : V.Opens), x ∈ U ∧
      Nonempty ((Scheme.Modules.pullback U.ι).obj M ≅ SheafOfModules.unit U.toScheme.ringCatSheaf))
    (K : V.OrderedAffineCover) : (OModulePresheaf.ofModules π M).CechFinite K :=
  (OModulePresheaf.ofModules π M).cechFinite_of_isProper
    (OModulePresheaf.isCoherent_ofModules_of_locallyTrivial π M htriv)
    (OModulePresheaf.isQuasicoherent_ofModules_of_locallyTrivial π M htriv) K
end S_AlgebraicGeometry_OModulePresheaf_cechFinite_ofModules_of_locallyTrivial
end FermatProofs
section

universe u

open CategoryTheory AlgebraicGeometry

theorem AlgebraicGeometry.OModulePresheaf.cechFinite_ofModules_of_locallyTrivial
    {R : Type u} [CommRing R] [IsNoetherianRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R)) [IsProper π]
    (M : V.Modules)
    (htriv : ∀ x : V, ∃ (U : V.Opens), x ∈ U ∧
      Nonempty ((Scheme.Modules.pullback U.ι).obj M ≅ SheafOfModules.unit U.toScheme.ringCatSheaf))
    (K : V.OrderedAffineCover) : (OModulePresheaf.ofModules π M).CechFinite K := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_cechFinite_ofModules_of_locallyTrivial.solution
end
