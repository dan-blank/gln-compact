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
def IsVertexSubgroup : Prop := ∃ S ≤ G, (S ⊔ In Y).relIndex G ≠ 0 ∧ (∀ y, y ∈ F ↔ (MulAction.orbit S y).Finite) ∧ ∃ a ∈ F, ∃ b ∈ F, ¬ Commute a b
def Kf : Fa p U := fun ψ => .span _ {c | c ∈ ContinuousTwistedCocycles ψ ∧ ∃ s, ∀ y : U, y.1 ∈ F → c y = s * (ψ y - 1)}
def VertexPerpFamily : Fa p U := pp (sat (Kf F U))
def VertexKilledCocycles : Fa p U := fun ψ => ContinuousTwistedCocycles ψ ⊓ ⨅ F, ⨅ _ : IsVertexSubgroup G F, Kf F U ψ
def VertexKilledPerp : Fa p U := pp (sat (VertexKilledCocycles G U))
def IsLargeOn₂ : Prop := ∃ (y : Fin 3 → U) (l : Fin 3 → U →* Multiplicative ℤ_[p]), (∀ i, (y i).1 ∈ F ∧ Continuous (l i)) ∧ (Matrix.of fun i j => (l i (y j)).toAdd).det ≠ 0
def Lo : Prop := IsOpenCharacteristicSubgroup U ∧ (∃ m, IsPersistentOfRank (In Y) U (VertexKilledPerp G) m) ∧ ∀ O ≤ U, IsOpen (O : Set Y.Q) → ∀ F, IsVertexSubgroup G F → IsLargeOn₂ F O ∧ ¬ VertexPerpFamily F O ≤ pp (VertexPerpFamily F O) ∧ ∃ F', IsVertexSubgroup G F' ∧ ∀ q ∈ O, F' ≠ F.map (MulAut.conj q).toMonoidHom
def GenericallyNondegeneratePerp : Prop := ∀ O ≤ U, IsOpen (O : Set Y.Q) → HoldsOffThinSet fun ψ => VertexKilledPerp G O ψ ⊓ pp (VertexKilledPerp G O) ψ = TwistedCoboundaries ψ
end
def K0 : Prop := ForallSurfaceGroups fun p _ Y => ∀ (F U : Subgroup Y.Q), IsOpen (U : Set Y.Q) → HoldsOffThinSet (fun ψ => sat (Kf F U) ψ = Kf F U ψ) ∧ ∀ ψ χ : Pt p U, Continuous ψ → χ * ψ = 1 → ¬ F.subgroupOf U ≤ ψ.ker → sat (Kf F U) ψ ≤ Kf F U ψ ∧ pq ψ (Kf F U χ) ≤ VertexPerpFamily F U ψ
end ProPGrothendieck.SO.U
