import ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.ComponentExistence
import ArtinConjecture.AllFieldsProofs.CrystallineLifting.GeometricIrreducibility.MinimalPrime
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem componentExistence_geometric : ST.kisinRingGeometricComponents (p := p) := ArtinAllFieldsProofs.GeometricallyIrreduciblePrime.minimalPrime_geometricallyIrreducible

end ArtinAllFieldsProofs.CrystallinePath
