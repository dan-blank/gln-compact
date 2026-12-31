import ArtinConjecture.AllFields.PatchedComplexes.TameLevel.Main
import ArtinConjecture.AllFields.PatchedComplexes.Intertwining.Main
import ArtinConjecture.AllFields.PatchedComplexes.Stages.Defs
namespace ArtinAllFields.Pat
variable (p : ℕ) [Fact p.Prime] (n : ℕ)

theorem stageSwap (a : ℕ) : ∃ b, StageSwap p (n + 1) a b := ⟨_, Cx.IntertwiningIntegral₃.main p n a⟩

end ArtinAllFields.Pat
