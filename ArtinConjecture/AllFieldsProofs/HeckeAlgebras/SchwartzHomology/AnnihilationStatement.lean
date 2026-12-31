import ArtinConjecture.AllFieldsProofs.PadicGroups.TriangularLevelData.Defs
set_option autoImplicit false
open scoped Pointwise TensorProduct Topology
open Filter NumberField CategoryTheory
noncomputable section
namespace ArtinAllFieldsProofs.P3_11

def IntegralWeightHeckeData.tr {R G : Type} [CommRing R] [Group G] (x : MonoidAlgebra R G) : MonoidAlgebra R G :=
  MonoidAlgebra.mapDomain (fun h => h⁻¹) x

def IntegralWeightHeckeData.IsInTameLevel {E : CharactersWithLocalConditions.Fld} [NumberField E] {N : ℕ} (p : ℕ) (Kt : ∀ w : AdelicSymplecticBasics.Pl E, Subgroup (GL (Fin N) (AdelicSymplecticBasics.Fv E w)))
    (g : ArithmeticGroupCohomology.GLa E N) : Prop :=
  ∀ w : AdelicSymplecticBasics.Pl E, ((p : 𝓞 E) ∈ w.asIdeal → ArithmeticGroupCohomology.localComponentGL w g = 1) ∧ ((p : 𝓞 E) ∉ w.asIdeal → ArithmeticGroupCohomology.localComponentGL w g ∈ Kt w)

end ArtinAllFieldsProofs.P3_11
