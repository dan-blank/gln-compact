import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.LemmasPart11.Part08
import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part21
import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part32
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.LocalFields.ValueGroup
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.CountRootOfUnity
import AnabelianGeometry.ProPGrothendieckConjecture.IwasawaAlgebraRigidity.SplitPrime.Statement
import AnabelianGeometry.ProPGrothendieckConjecture.IwasawaAlgebraRigidity.PlacesStatements
import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part09
import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part34
import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part38

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.G
open ProPGrothendieck.CuspidalExtension Multiplicative Filter Topology Function AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions MulAut
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open ProPGrothendieck.IR (ContinuousTwistedCocycles mem_Zc_iff_continuous_cocycle)
open AbsoluteGrothendieck.L0 (Qb)
open scoped MvPowerSeries.WithPiTopology Classical
variable {p : ℕ} [hp : Fact p.Prime] {g n : ℕ} {K Ω P E : Type} [Field K] [Field Ω] [Algebra K Ω] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E] {X : Mx (cy p K Ω) g n P E} {ι : Ω →+* Qb p} {Y : LocalTripod X ι}
namespace TailLayer
variable (Z : TailLayer Y)
def IsThreeCoordinateMap (l : Z.O →* PadicCoordinateGroup p 3) : Prop := Continuous l ∧ (l (Z.i (Y.c 0))).toAdd = ![0, 0, -2] ∧ (l Z.x).toAdd = ![1, 1, 0] ∧ (l (conjNormal Z.a Z.x)).toAdd 0 = -1 ∧ (∀ (k : Fin 2) (y : Z.O), y.1 ∈ Z.R k → (l y).toAdd k.castSucc = 0) ∧
  ∀ e (h : Z.PreservesLayerAndMarks e) y k, (l (κ h y)).toAdd k = cy p K Ω (X.π e) * (l y).toAdd k
end TailLayer
end ProPGrothendieck.MotivicMarkedExtensions.G
