import ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.Cover
import ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.HondaModule.WeilPairing
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Covers.TowerExistence
namespace ArtinSoluble.L.Loc
variable {p : ℕ} [Fact p.Prime]

theorem exists_curve (odd : p ≠ 2) (z : P.Roots p) : ∃ 𝔈 : Curve p, 𝔈.toRoots = z := Std.exists_curve odd z
theorem nonempty_model (𝔈 : Curve p) (K : PField p) [FiniteDimensional ℚ_[p] K] [HasQuad K] : Nonempty (Model 𝔈 K) := 
  LocalModelProperties.nonempty 𝔈 (unramifiedQuadratic_le_iff_hasQuad.2 ‹_›)

end ArtinSoluble.L.Loc
