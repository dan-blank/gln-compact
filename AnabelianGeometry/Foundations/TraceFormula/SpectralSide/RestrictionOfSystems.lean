import AnabelianGeometry.Foundations.TraceFormula.SpectralSide.Part01
import AnabelianGeometry.Foundations.Statements.BaseChange.IndependenceOfExtension
noncomputable section
open Classical Polynomial Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics _root_.PadicSections.G.HE
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ}

theorem restrictionOfSystems_of_reciprocity : E0 → PointsAreDegreeOnePlaces → Rec → B2 := by
  intro hE hP hR l _ ka K _ _ _ C _ S j sq h hl hs X ta T hT hX a b c
  obtain ⟨χ, p, q⟩ := spectralSide_lemma_of_reciprocity hE hP hR l ka K C S j sq h hl hs X ta T hT hX a b c
  exact ⟨⟨_, rfl, rfl, extensionChart_ok hE h hX⟩, χ, p, fun A A' hB n hn => (q A A' hB n hn).1⟩

end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
