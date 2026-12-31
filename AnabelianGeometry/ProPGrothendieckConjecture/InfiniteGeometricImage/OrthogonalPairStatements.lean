import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeQuotientStatements
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.JumpDivisors
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.Regularity

noncomputable section
namespace ProPGrothendieck.SO.U
open ProPGrothendieck.VirtuallySolubleAction (HoldsForPowersOnAllLayers FiniteOrderCharacters₂ Pt Fa HoldsOffThinSet HoldsOffThinSubset HoldsAtGeneralFiniteOrderPoints IsPrimeDivisorOfDisc sat pq pp IsPersistentOfRank ProjectorPolarDivisors J2 J4 J5 rs)
open ProPGrothendieck.IR (ContinuousTwistedCocycles TwistedCoboundaries)
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
section
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} (G : Subgroup (MulAut Y.Q)) (F U : Subgroup Y.Q)
def PairingVanishesOn (a b : Y.Q) : Prop := a ∈ U → ∀ (m : b ∈ U) l, IsPairingDual U a l → l ⟨b, m⟩ = 1
def Og (a b : Y.Q) : Prop := ∀ O, IsOpenCharacteristicSubgroup O → ∀ g (n : ℕ), PairingVanishesOn O (a ^ n) (g * b ^ n * g⁻¹)
end
end ProPGrothendieck.SO.U
