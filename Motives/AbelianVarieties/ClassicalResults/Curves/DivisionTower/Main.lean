import Motives.AbelianVarieties.ClassicalResults.Curves.DivisionTower.FiniteLevelZero
import Motives.AbelianVarieties.ClassicalResults.Curves.DivisionTower.Integrality
import Motives.AbelianVarieties.ClassicalResults.Curves.DivisionTower.TaylorInjective
import Motives.AbelianVarieties.ClassicalResults.Curves.DivisionTower.InvariantsOrbit
import Motives.AbelianVarieties.ClassicalResults.Curves.DivisionTower.ThetaNoCommonZero
import Motives.AbelianVarieties.ClassicalResults.Curves.DivisionTower.ComplexPoints
import Motives.AbelianVarieties.ClassicalResults.Curves.DivisionTower.ThetaCharacteristics
import Motives.AbelianVarieties.ClassicalResults.Curves.DivisionTower.FreeTranslations
import Motives.AbelianVarieties.ClassicalResults.Curves.DivisionTower.GaloisCoordinates
import Motives.AbelianVarieties.ClassicalResults.Curves.DivisionTower.ArtinRankBound
import Motives.AbelianVarieties.ClassicalResults.Curves.DivisionTower.DerivationExtension
import Motives.AbelianVarieties.ClassicalResults.Curves.DivisionTower.BirkhoffGrothendieck
import Motives.AbelianVarieties.ClassicalResults.Curves.DivisionTower.FieldOfDefinition
import Motives.AbelianVarieties.ClassicalResults.Curves.DivisionTower.EisensteinTheorem
import Motives.AbelianVarieties.ClassicalResults.Curves.DivisionTower.LeadingCoefficients
import Motives.AbelianVarieties.ClassicalResults.Curves.DivisionTower.FiniteModel
import Motives.AbelianVarieties.ClassicalResults.Curves.DivisionTower.TranslationsPreserveModel
import Motives.AbelianVarieties.ClassicalResults.Curves.DivisionTower.SpecialFibreIntegral
import Motives.AbelianVarieties.ClassicalResults.Curves.DivisionTower.ThetaQuotients
import Motives.AbelianVarieties.ClassicalResults.Curves.DivisionTower.TaylorConvergence
import Motives.AbelianVarieties.ClassicalResults.Curves.DivisionTower.NullstellensatzPatch
import Motives.AbelianVarieties.ClassicalResults.Curves.DivisionTower.BoundedCoefficients
import Motives.AbelianVarieties.ClassicalResults.Curves.DivisionTower.NullstellensatzBase
import Motives.AbelianVarieties.ClassicalResults.Curves.DivisionTower.Converse
import Motives.AbelianVarieties.ClassicalResults.Curves.DivisionTower.CurvesInFamilies
import Motives.AbelianVarieties.ClassicalResults.Families.Properties.WeilPairingGalois
import Motives.AbelianVarieties.ClassicalResults.Families.Properties.Rigidity
import Motives.AbelianVarieties.ClassicalResults.Families.Properties.Monodromy

namespace AbelianMotives.ClassicalResults₂.Curves
open ShtukaTheory.Abelian

theorem leaves (ℓ : ℕ) [Fact ℓ.Prime] (g : ℕ) : Leaves ℓ g where
  finiteZero _ := by apply lFiniteZero
  integral _ := by apply lIntegral
  injective _ := by apply lInjective
  orbit _ := by apply lOrbit
  noZero _ := by apply lNoZero
  existsPoint _ := by apply lExistsPoint
  translate := by apply lTranslate
  free _ := by apply lFree
  finiteAt _ := by apply lFiniteAt
  rank _ := by apply lRank
  derivation _ := by apply lDerivation
  split _ := by apply lSplit
  field := by apply lField
  eisenstein := by apply lEisenstein
  poles _ := by apply lPoles
  finiteModel _ := by apply lFiniteModel
  deckMem _ := by apply lDeckMem
  connected _ := by apply lConnected
  existsTheta _ := by apply lExistsTheta
  sums _ := by apply lSums
  unit := by apply lUnit
  span := by apply lSpan
  cover := by apply lCover

variable {ℓ : ℕ} [Fact ℓ.Prime] {g : ℕ} {X : Family ℓ g}

theorem moduli (h : ∃ M : Moduli' ℓ, ∀ g, 0 < g → HasCurves' (M.family g)) :
    ∃ M : Moduli ℓ, M.Pairing ∧ M.HasCurves :=
  moduli_of_all_leaves (leaves ℓ) (lGalPairing ℓ) (lRigid ℓ) (lMonodromy ℓ) h

end AbelianMotives.ClassicalResults₂.Curves
