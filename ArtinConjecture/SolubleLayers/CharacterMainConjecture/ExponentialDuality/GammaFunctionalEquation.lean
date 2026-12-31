import ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Unit.Main
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Reciprocity.ExtensionToAllCharacters
noncomputable section
namespace ArtinSoluble.C.Loc10
open Rec Rec.LF Filter Topology
variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)} [FiniteDimensional ℚ_[p] K]
  {𝒢 : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢] [IsFiniteZpModule p 𝒢] (A : Ab K 𝒢) (z : P.Roots p) (U : Unif p K)

theorem hasWts_eps_div {χ : Rec.Char p 𝒢} {k} (h : HasIntegerWeights (χ.on A.art) k) : HasIntegerWeights ((A.eps / χ).on A.art) (1 - k) := by
  filter_upwards [h, A.hasIntegerWeights_eps, eventually_ne_nhds one_ne_zero] with a e e' a0
  apply mul_right_cancel₀ (algChar_ne k a0)
  rw [← Ops.algChar_add a0, sub_add_cancel, ← e, ← Ops.on_mul, div_mul_cancel, e']

end ArtinSoluble.C.Loc10
