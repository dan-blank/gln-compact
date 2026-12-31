import ArtinConjecture.AllFieldsProofs.HeckeAlgebras.SchwartzLifting.Defs
set_option autoImplicit false
open scoped Pointwise Topology
open NumberField
noncomputable section
namespace ArtinAllFieldsProofs.P3_11

variable {E : CharactersWithLocalConditions.Fld} [NumberField E] {N : ℕ}

def GLIwahoriLevelData.IsInCongruenceLevel (p b : ℕ) (Kt : ∀ w : AdelicSymplecticBasics.Pl E, Subgroup (GL (Fin N) (AdelicSymplecticBasics.Fv E w))) (g : ArithmeticGroupCohomology.GLa E N) : Prop :=
  ∀ w : AdelicSymplecticBasics.Pl E, ((p : 𝓞 E) ∈ w.asIdeal → ∀ i j, ∃ y ∈ w.adicCompletionIntegers E,
      (ArithmeticGroupCohomology.localComponentGL w g).val i j = (if i = j then 1 else 0) + (p : AdelicSymplecticBasics.Fv E w) ^ b * y) ∧
    ((p : 𝓞 E) ∉ w.asIdeal → ArithmeticGroupCohomology.localComponentGL w g ∈ Kt w)

def GLIwahoriLevelData.IsDiagPowersAtP (p : ℕ) (t : ArithmeticGroupCohomology.GLa E N) : Prop :=
  ∀ w : AdelicSymplecticBasics.Pl E, ((p : 𝓞 E) ∈ w.asIdeal →
      (ArithmeticGroupCohomology.localComponentGL w t).val = Matrix.diagonal (fun j : Fin N => (p : AdelicSymplecticBasics.Fv E w) ^ ((j : ℕ) + 1))) ∧
    ((p : 𝓞 E) ∉ w.asIdeal → ArithmeticGroupCohomology.localComponentGL w t = 1)

end ArtinAllFieldsProofs.P3_11
