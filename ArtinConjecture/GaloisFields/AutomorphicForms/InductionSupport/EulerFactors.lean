import ArtinConjecture.GaloisFields.Families.Statements.Defs
import Functoriality.SmallRank.PadicGroups.JacquetExponents.PolynomialRoots
import Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.NumberTheoreticLemmas
import Functoriality.SmallRank.NumberFields.QuadraticCMExtensions.SplitAndUnramifiedPlaces
import Functoriality.SmallRank.AutomorphicForms.NonSolubleDescent.LocalDivisionAlgebra
import Functoriality.SmallRank.Assembly.TensorProduct.CoreHypotheses
open NumberField IsDedekindDomain Filter DworkFamily.St Polynomial
open AutomorphicTensorProduct (CF satI eulerPolynomial₂)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArtinGaloisProofs.l3b

theorem isobaricSatake_singleton₇ {k : Fld} [NumberField k] {n : ℕ} (hn : 0 < n) (φ : RamanujanSelberg.G k n → ℂ) (π : AutomorphicRepresentationsGL.Cusp k (Fin n))
    (hl : RamanujanSelberg.Link φ π) (v : RamanujanSelberg.Pl k) (a : Multiset ℂ) (ha : RamanujanSelberg.Sat v φ a) : satI {AutomorphicTensorProduct.cf π hn} v = a := by
  have h1 := (RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds k n φ π v hl).1 a ha
  rw [satI, Multiset.singleton_bind]
  exact h1.2

end ArtinGaloisProofs.l3b
