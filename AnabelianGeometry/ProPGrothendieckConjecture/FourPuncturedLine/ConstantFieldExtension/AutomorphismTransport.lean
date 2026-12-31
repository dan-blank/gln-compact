import AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.MovingPointInvolution
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.DescentSteps
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.QuotientsThroughProP

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine.Z
open IntermediateField Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension Filter Topology
section
variable {k F F' : Type} [Field k] [Field F] [Algebra k F] [Field F'] [Algebra k F'] (φ : F ≃ₐ[k] F') {u : F} {u' : F'} (x : k)
variable {φ}
variable {p : ℕ} [Fact p.Prime] {K P E : Type} [Field K] [CharZero K] [Group P] [TopologicalSpace P] [Group E] [TopologicalSpace E] {M : Mx (cy p ℚ K) 0 4 P E} {ε : ℕ → K}
theorem nf_g [IsAlgClosure ℚ K] (ι ι' : K →+* F) : ∃ g : K ≃ₐ[ℚ] K, ∀ z, ι (g z) = ι' z := by
  have : CharZero F := (RingHom.charZero_iff ι.injective).1 inferInstance
  let _ := ι.toAlgebra
  have : IsScalarTower ℚ K F := .of_algebraMap_eq fun c => (map_ratCast ι c).symm
  exact ⟨AlgHom.restrictNormal' ι'.toRatAlgHom K, fun z => AlgHom.restrictNormal_commutes ι'.toRatAlgHom K z⟩
end
end ProPGrothendieck.FourPuncturedLine.Z
