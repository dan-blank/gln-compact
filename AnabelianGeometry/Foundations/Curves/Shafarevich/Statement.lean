import AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.RankOneStatements
import AnabelianGeometry.Foundations.CurvesGoodReduction.Tower.Defs
import AnabelianGeometry.Foundations.GaloisRepresentations.CyclotomicCharacter.Defs
import AnabelianGeometry.Foundations.FundamentalGroups.GenusOneFiniteness.Statement
import AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCocycles.LowerCentralSeries
import AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCocycles.Defs
import AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCocycles.PermutationZetaFunctions
import AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOneTower.StatementsAtCuspNumber
import AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOne.DescentStatements
import AnabelianGeometry.Foundations.FundamentalGroups.CyclicCoverFiniteness.Statement

namespace PadicSections.G.ShafarevichCurves
open _root_.PadicSections.B _root_.PadicSections.V PadicSections.G.MultiplicityOne₂ PadicSections.G.Fin1 IsLocalRing

section
variable (Ω L : Type) {M : Type} [Field Ω] [Field L] [Field M] [Algebra Ω L] [Algebra L M]
def IsPlaceOverConstants₄ (W : ValuationSubring M) : Prop := W ≠ ⊤ ∧ ∀ c : Ω, algebraMap L M (algebraMap Ω L c) ∈ W
variable (M) in
def ActsFreelyOnPlaces : Prop := ∀ W : ValuationSubring M, IsPlaceOverConstants₄ Ω L W → ∀ σ : M ≃ₐ[L] M, (∀ a : M, σ a ∈ W ↔ a ∈ W) → σ = 1
variable {Ω L} {O : ValuationSubring Ω} {Fb Mb : Type} [Field Fb] [Field Mb] [Algebra (ResidueField O) Fb] [Algebra Fb Mb]
end
end PadicSections.G.ShafarevichCurves
