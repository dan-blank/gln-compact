import AnabelianGeometry.Foundations.GaloisCohomology.ContinuousCocycles.Defs
import AnabelianGeometry.Foundations.FundamentalGroups.ProLTower.Clauses

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

def ExistsStableLattice : Prop := ∀ (l : ℕ) [Fact l.Prime] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  (m : Type) [Fintype m] [DecidableEq m] (W : G →* Matrix.GeneralLinearGroup m (EllAdicAlgClosure l)),
  (∀ i k, Continuous fun g => (W g).val i k) →
  (∃ L : IntermediateField ℚ_[l] (EllAdicAlgClosure l), FiniteDimensional ℚ_[l] L ∧ ∀ g i k, (W g).val i k ∈ L) →
  ∃ (O : Type) (_ : CommRing O) (_ : IsDomain O) (_ : IsDiscreteValuationRing O) (_ : Algebra ℤ_[l] O)
    (_ : Module.Finite ℤ_[l] O) (j : O →+* EllAdicAlgClosure l) (P : Matrix.GeneralLinearGroup m (EllAdicAlgClosure l)),
    Function.Injective j ∧ (∀ (o : O) (c : ℕ), o ∈ Ideal.span {(l : O) ^ c} ↔ ‖j o‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ c) ∧
    (∀ g i k, ∃ o : O, (P⁻¹ * W g * P).val i k = j o) ∧
    ∀ c : ℕ, ∃ U : Subgroup G, IsOpen (U : Set G) ∧ ∀ u ∈ U, ∀ i k, ∃ o ∈ Ideal.span {(l : O) ^ c},
      ((P⁻¹ * W u * P).val - 1) i k = j o

def LatticeFormVector {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] (j : O →+* EllAdicAlgClosure l) {m : Type} [Fintype m] [DecidableEq m]
    (P : Matrix.GeneralLinearGroup m (EllAdicAlgClosure l)) (f : Module.Dual O (m → O)) : m → EllAdicAlgClosure l :=
  P.val.mulVec fun i => j (f (Pi.single i 1))

end AffineCurveCorrespondences
end G
end PadicSections
