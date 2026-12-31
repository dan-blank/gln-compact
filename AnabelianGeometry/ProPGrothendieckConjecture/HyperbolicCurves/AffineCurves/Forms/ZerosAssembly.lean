import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Forms.ZerosAtConjugatePlaces
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.OpenSubgroupRestriction.Main

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Pointwise
theorem additive_map_alternating_product {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q} {l : Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair O 1 l) {g : Fin 4 → Q} (h : ∀ i, g i ∈ O) {o o' : Q} (m : o ∈ O) (m' : o' ∈ O) :
    l (g 0 * (g 1)⁻¹ * (g 2)⁻¹ * g 3 * o * o'⁻¹) = l (g 0) - l (g 1) - l (g 2) + l (g 3) - (l o' - l o) := by
  have a := mul_mem (h 0) (inv_mem (h 1))
  have b := mul_mem a (inv_mem (h 2))
  have c := mul_mem b (h 3)
  rw [trivial_cocycle_map_mul z (mul_mem c m) (inv_mem m'), trivial_cocycle_map_mul z c m, trivial_cocycle_map_mul z b (h 3), trivial_cocycle_map_mul z a (inv_mem (h 2)), trivial_cocycle_map_mul z (h 0) (inv_mem (h 1)), additive_cocycle_inv z (h 1), additive_cocycle_inv z (h 2), additive_cocycle_inv z m']
  ring
end ProPGrothendieck.HyperbolicCurves
