import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.TransferStatements

noncomputable section
namespace ProPGrothendieck.SO.D
open ProPGrothendieck.SO.V MulAction Multiplicative
open ProPGrothendieck.SO.U (IsPairingDual)
def H2 (p : ℕ) (F : Type) [Group F] [TopologicalSpace F] : Prop := ∀ c : F → F → ZMod p, Z2 1 c → ∃ u, IsCoboundaryOn ⊤ 1 c u
def InfiniteIndexClosedSubgroups : Prop := ForallSurfaceGroups fun p _ Y => FirstCountableTopology Y.Q ∧ ∀ N : Subgroup Y.Q, IsClosed (N : Set Y.Q) → ¬ IsOpen (N : Set Y.Q) → H2 p N
end ProPGrothendieck.SO.D
