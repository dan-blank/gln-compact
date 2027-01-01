import ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Division.Main
import ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Fraction.ResidueSymbol
import ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.IntegralModel.ValuationRing
noncomputable section
open scoped Matrix
namespace ArtinSoluble.Z.K.ResidueDiscCover.Pair
open C.Rec (Disc)
open C.Rec.Symb Function
variable {p : ℕ} [Fact p.Prime] {J T R : Type} [Fintype J] [DecidableEq J] [CommRing R] {D : Disc p J T}
  {a b t w : J → R} {ρ F : R} {φ : R →+* D.int} {r : ℂ_[p]}

variable (φ) in
abbrev Sys (b : J → R) : Prop := D.IsSys fun j => (φ (b j)).1

variable (φ r) in
def Ker (b : J → R) : Ideal R := (ann D (D.inv fun j => (φ (b j)).1) (norm_nonneg r)).comap φ
variable {ι : ℂ →+* ℂ_[p]} [Algebra (complexPadicIntegers ι) R] {c : complexPadicIntegers ι}

end ArtinSoluble.Z.K.ResidueDiscCover.Pair
