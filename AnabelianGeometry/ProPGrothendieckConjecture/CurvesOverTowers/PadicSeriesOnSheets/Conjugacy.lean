import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.HyperbolicCurve
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.Part01
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.TowerFieldMaps.LyingOver.ClosedField
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.CuspMatching.OpenKernel.Characters

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open ProPGrothendieck.Birational₂ ProPGrothendieck.SenTheoryCharts ProPGrothendieck.HyperbolicCurves IntermediateField Filter Topology AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
variable {p n : ℕ} [hp : Fact p.Prime]
theorem small_comap_conj {B : Subgroup (padicAbsGaloisGroup p)} (h : HasFewCyclicDegreePExtensions B) (σ : padicAbsGaloisGroup p) : HasFewCyclicDegreePExtensions (B.comap (MulAut.conj σ).toMonoidHom) := h.imp fun D a H => by
  have c : Continuous (MulAut.conj σ⁻¹).toMonoidHom := IsTopologicalGroup.continuous_conj σ⁻¹
  let f := (MulAut.conj σ⁻¹).toMonoidHom.subgroupComap H.toSubgroup
  have s : Function.Surjective f := MonoidHom.subgroupComap_surjective_of_surjective _ _ (MulAut.conj σ⁻¹).surjective
  exact le_trans (Set.encard_le_encard_of_injOn (t := {φ : H.comap _ c →* Multiplicative (ZMod p) | Continuous φ ∧ ∀ u : H.comap _ c, u.1 ∈ B → φ u = 1}) (f := fun φ => φ.comp f) (fun φ m => And.intro (m.1.comp ((c.comp continuous_subtype_val).subtype_mk _)) fun u o => m.2 _ (show σ * (σ⁻¹ * u.1 * σ⁻¹⁻¹) * σ⁻¹ ∈ B by simpa [mul_assoc] using o))
    fun _ _ _ _ e => (MonoidHom.cancel_right s).1 e) (a (H.comap _ c))
variable {X Y : HyperbolicCurve} {Z Z' : ClosedCurveField p} {A : CurveWithCusps Z} {A' : CurveWithCusps Z'} {ω ω' ι ι'} (M : tbM n X A ω ι) (M' : tbM n Y A' ω' ι')
include M
include M'
end ProPGrothendieck.CurvesOverTowers
