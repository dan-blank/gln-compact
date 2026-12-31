import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.LemmasPart11.Part11
import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part21
import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part32
import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part38
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.LocalFields.ValueGroup
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.CountRootOfUnity
import AnabelianGeometry.ProPGrothendieckConjecture.IwasawaAlgebraRigidity.SplitPrime.Statement
import AnabelianGeometry.ProPGrothendieckConjecture.IwasawaAlgebraRigidity.PlacesStatements
import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part09
import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part34
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.MarkedGroups.ReferenceCurve
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.Translation

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.G
open ProPGrothendieck.CuspidalExtension Multiplicative Filter Topology Function AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions MulAut ProPGrothendieck.IR
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open AbsoluteGrothendieck.L0 (Qb)
open scoped MvPowerSeries.WithPiTopology Classical
variable {p : ℕ} [hp : Fact p.Prime] {g n : ℕ} {K Ω P E : Type} [Field K] [Field Ω] [Algebra K Ω] [Group P] [TopologicalSpace P] [Group E] [TopologicalSpace E] {X : Mx (cy p K Ω) g n P E} {ι : Ω →+* Qb p} (Y : LocalTripod X ι) (a : P)
def TripodConjugateCondition : Prop := AbsoluteGenusZero.IsFreeProPOn p ⊤ ![a, Y.i (Y.c 1)] ∧ Y.i (Y.c 0) = a * (Y.i (Y.c 1))⁻¹ * a⁻¹ ∧ ∀ y, y ∈ ⋃₀ CuspGroups₄ X.S ↔ ∃ t, IsConj (Y.i (Y.T.c 2 t)) y
variable [Pf P] [Pf E]
variable {Y a}
end ProPGrothendieck.MotivicMarkedExtensions.G
