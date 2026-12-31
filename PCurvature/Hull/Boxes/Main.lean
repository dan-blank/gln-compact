import PCurvature.Hull.Words.Scales
import PCurvature.Hull.Boxes.Parts.One
import PCurvature.Hull.Boxes.Parts.Three

namespace PCurvatureTheory.Hull
open Filter Topology NumberField Module Boxes
open Fintype (card)

theorem theoremK_of_words (h : ∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F] (ι : F →+* ℂ), ¬ComplexEmbedding.IsReal ι →
    ∀ (m σ : Type) [Fintype m] [Fintype σ] [DecidableEq σ] [Nonempty σ] (𝒰 : Ultrafilter ℕ), (𝒰 : Filter ℕ) ≤ atTop →
    WordsOne F m σ 𝒰 ι ∧ WordsTwo F m σ 𝒰 ∧ WordsThree F m σ 𝒰) : TheoremK := fun F _ _ _ ι hι m σ _ _ _ _ =>
  ⟨partOne hι fun 𝒰 hU => (h F ι hι m σ 𝒰 hU).1, partTwo hι fun m _ 𝒰 hU => (h F ι hι m σ 𝒰 hU).2.1,
    partThree hι fun 𝒰 hU => (h F ι hι m σ 𝒰 hU).2.2⟩

end PCurvatureTheory.Hull
