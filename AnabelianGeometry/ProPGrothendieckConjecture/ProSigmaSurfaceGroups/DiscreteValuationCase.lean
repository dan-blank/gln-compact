import AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups
import AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.LevelMaps
import AnabelianGeometry.ProPGrothendieckConjecture.HomConjecture.AlgebraicSubextensionFinite
import AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Homomorphisms.GeometricKernelField

noncomputable section
namespace ProPGrothendieck.ProSigmaSurfaceGroups
open IntermediateField
theorem mem_valuationSubring_of_isAlgebraic {A Ω : Type} [Field A] [Field Ω] [Algebra A Ω] (V : ValuationSubring Ω) (h : ∀ c, algebraMap A Ω c ∈ V) {x : Ω}
    (hx : IsAlgebraic A x) : x ∈ V := by
  let _ : Algebra A V := ((algebraMap A Ω).codRestrict V h).toAlgebra
  have : IsScalarTower A V Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (hx.isIntegral.tower_top (A := V))
  exact y.2

end ProPGrothendieck.ProSigmaSurfaceGroups
