import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.Basic
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.Translation
import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part03
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.FreeBasis
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.StandardCusps.Main
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.LayerTower.Main
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.TowerLemmas
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.Homomorphisms
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.SemilinearExtension
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.DivisibleElements.Main
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.RootExponent
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.LargerConstantsAction.Main
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.OpenSubgroupFixedField.Main
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.MarkedLine.Main
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.Rigidity.CharacterStabilizer
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.Rigidity.FiniteOrderCharacter

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.G
open ProPGrothendieck.CuspidalExtension Multiplicative Function PadicInt
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [Group V] [TopologicalSpace V] [Pf V] (T : CuspidalExtension.ProPSurfaceGroup p 0 3 V)
abbrev nmA (k : Fin 3) : AbsoluteGenusZero.Cusp₂ T := AbsoluteGenusZero.standardCusp T k
abbrev nmL : V → ℤ_[p] := AbsoluteGenusZero.ps ⊤ (nmA T 0) (nmA T 2)
def ShiftedCocycle (Φ : V → ZMod (p ^ 1) → ℤ_[p]) : Prop := (∀ i, Continuous (Φ · i)) ∧ (∀ y z i, Φ (y * z) i = Φ y i + Φ z (i - toZModPow 1 (nmL T y))) ∧ (∀ i, Φ (T.c 0 (ofAdd 1)) i = 0) ∧
  ∀ i, Φ (T.c 1 (ofAdd 1)) i = if i = 0 then 1 else 0
end ProPGrothendieck.MotivicMarkedExtensions.G
