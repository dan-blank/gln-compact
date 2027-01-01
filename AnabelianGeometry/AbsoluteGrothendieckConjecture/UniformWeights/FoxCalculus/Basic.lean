import AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.IntermediateStatements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.FreeBases
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CoverHomologyAutomorphisms.PadicIntegersFreeProP
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Statement

namespace AbsoluteGrothendieck.UniformWeights.HasFoxDerivativePresentation
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem prod_commutator_map {G H : Type} [Group G] [Group H] (ψ : G →* H) {g : ℕ} (α β : Fin g → G) :
    (List.ofFn fun i => ψ (α i) * ψ (β i) * (ψ (α i))⁻¹ * (ψ (β i))⁻¹).prod =
      ψ (List.ofFn fun i => α i * β i * (α i)⁻¹ * (β i)⁻¹).prod := by
  rw [map_list_prod, List.map_ofFn]
  simp [Function.comp_def]

end
end AbsoluteGrothendieck.UniformWeights.HasFoxDerivativePresentation
