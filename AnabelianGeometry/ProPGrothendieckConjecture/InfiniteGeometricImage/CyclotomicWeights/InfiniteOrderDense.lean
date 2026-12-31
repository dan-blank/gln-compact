import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CyclotomicWeights.Statements.ComplexBases

noncomputable section
namespace ProPGrothendieck.SO.S
open Filter Topology Matrix
variable {p : ℕ} [Fact p.Prime] {m : ℕ}
abbrev integralMatrixCoe : Matrix (Fin m) (Fin m) ℤ_[p] →+* Matrix (Fin m) (Fin m) ℚ_[p] := PadicInt.Coe.ringHom.mapMatrix
end ProPGrothendieck.SO.S
