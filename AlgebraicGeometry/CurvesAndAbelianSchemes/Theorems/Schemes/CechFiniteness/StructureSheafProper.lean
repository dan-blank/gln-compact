import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechFiniteness.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.RingTheory.Noetherian.Basic
namespace FermatProofs.S_AlgebraicGeometry_OModulePresheaf_cechFinite_unit_of_isProper

universe u

p2m_open "CategoryTheory AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_OModulePresheaf_cechFinite_unit_of_isProper.AlgebraicGeometry"

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "IsProper Spec Scheme IsAffineOpen IsAffineOpen.isLocalization_basicOpen OModulePresheaf OModulePresheaf.unit OModulePresheaf.cechFinite_of_isProper"
namespace OModulePresheaf
p2m_export "AlgebraicGeometry.OModulePresheaf" "CechFinite IsCoherent IsQuasicoherent"
p2m_open "AlgebraicGeometry.OModulePresheaf AlgebraicGeometry"

variable {R : Type u} [CommRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R))

theorem isCoherent_unit : (OModulePresheaf.unit π).IsCoherent :=
  fun U => Module.Finite.self Γ(V, U.1)

theorem isQuasicoherent_unit : (OModulePresheaf.unit π).IsQuasicoherent := by
  intro U f
  have := U.2.isLocalization_basicOpen f
  refine ⟨fun x => ?_, fun y hy => ?_⟩
  · change ↑Γ(V, V.basicOpen f) at x
    obtain ⟨⟨y, ⟨_, n, rfl⟩⟩, h⟩ := IsLocalization.surj (Submonoid.powers f) x
    refine ⟨n, y, ?_⟩
    show (V.presheaf.map (homOfLE (V.basicOpen_le f)).op).hom y
      = (V.presheaf.map (homOfLE (V.basicOpen_le f)).op).hom (f ^ n) * x
    rw [mul_comm]
    exact h.symm
  · obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers f) Γ(V, V.basicOpen f) y).mp hy
    exact ⟨n, hn⟩

end AlgebraicGeometry.OModulePresheaf

theorem solution
    {R : Type u} [CommRing R] [IsNoetherianRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R)) [IsProper π]
    (K : V.OrderedAffineCover) : (OModulePresheaf.unit π).CechFinite K :=
  AlgebraicGeometry.OModulePresheaf.cechFinite_of_isProper _
    (AlgebraicGeometry.OModulePresheaf.isCoherent_unit π)
    (AlgebraicGeometry.OModulePresheaf.isQuasicoherent_unit π) K
end S_AlgebraicGeometry_OModulePresheaf_cechFinite_unit_of_isProper
end FermatProofs
section

universe u

open CategoryTheory AlgebraicGeometry

theorem AlgebraicGeometry.OModulePresheaf.cechFinite_unit_of_isProper
    {R : Type u} [CommRing R] [IsNoetherianRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R)) [IsProper π]
    (K : V.OrderedAffineCover) : (OModulePresheaf.unit π).CechFinite K := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_cechFinite_unit_of_isProper.solution
end
