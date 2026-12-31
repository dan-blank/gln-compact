import AnabelianGeometry.Foundations.Statements.KummerTheory.DegreeZeroDivisors
import AnabelianGeometry.Foundations.Statements.KummerTheory.OrderAtPlace
import AnabelianGeometry.Foundations.Statements.KummerTheory.CommonFrobenius
import AnabelianGeometry.Foundations.GaloisRepresentations.TripodFamily.Statement
import AnabelianGeometry.Foundations.GaloisRepresentations.OrdinaryPlaces.Defs
import AnabelianGeometry.Foundations.Valuations.DecompositionGroups.Statement
import AnabelianGeometry.Foundations.FundamentalGroups.ProLTower.Clauses

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots CharacterSumRootsModLevel EulerProductAndPowerSums KummerReductionSourceData

def PlacesBasicProperties : Prop := ForallGlobalFunctionField fun p _ _ _ K _ _ => ∀ (X : Cv K) (w : ValuationSubring (HE.Cl K)), FiniteDimensional K X.F → w ≠ ⊤ →
  (∃! rs : w →+* kF (K := K) p, ∀ x : w, w.valuation ((x : HE.Cl K) - (rs x : HE.Cl K)) < 1) ∧ (∃ g ∈ X.G, ∃ n, HE.Fr p g w n) ∧
  (∀ g, HE.act g w = w → (g ∈ HE.barPart (K := K) p ⊤ ↔ HE.InertAt g w) ∧ ∀ n, 1 ≤ n → ((∀ c ∈ HE.kSet (K := K) p, g c = c ^ p ^ n) ↔ HE.Fr p g w n)) ∧
  (∃ t ∈ X.F, IsUniformiserOfSubfield X.F.toSubfield w t ∧ IsUniformiserOfSubfield (ConstantFieldCompositum₄ p X) w t) ∧ (∀ w', w'.comap (algebraMap X.F (HE.Cl K)) = w.comap (algebraMap X.F (HE.Cl K)) → ∃ g ∈ X.G, HE.act g w = w') ∧
  ∃ T : Finset (ValuationSubring (HE.Cl K)), ∀ w', w'.comap (algebraMap X.F (HE.Cl K)) = w.comap (algebraMap X.F (HE.Cl K)) →
    ∃ v ∈ T, ∃ g ∈ HE.barPart (K := K) p X.G, HE.act g v = w'

end AffineCurveCorrespondences
end G
end PadicSections
