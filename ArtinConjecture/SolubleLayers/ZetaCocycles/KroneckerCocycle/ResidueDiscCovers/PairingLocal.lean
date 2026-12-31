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

def GeneratedIdeal (ρ : R) (b : J → R) : Ideal R := .span (insert ρ (.range b))
theorem rho_mem : ρ ∈ GeneratedIdeal ρ b := Ideal.subset_span (.inl rfl)
theorem gen_mem (b : J → R) (j) : b j ∈ GeneratedIdeal ρ b := Ideal.subset_span (.inr ⟨j, rfl⟩)
variable (φ) in
abbrev Sys (b : J → R) : Prop := D.IsSys fun j => (φ (b j)).1

variable (φ) in
def sy (F : R) (b : J → R) : C.Rec.M p J := D.mul (φ F).1 (D.inv fun j => (φ (b j)).1)

variable (φ r) in
def Ker (b : J → R) : Ideal R := (ann D (D.inv fun j => (φ (b j)).1) (norm_nonneg r)).comap φ
theorem mem_ker : F ∈ Ker φ r b ↔ ‖sy φ F b‖ ≤ ‖r‖ := Iff.rfl

variable {ι : ℂ →+* ℂ_[p]} [Algebra (complexPadicIntegers ι) R] {c : complexPadicIntegers ι}

theorem const_rad {I : Ideal R} (c0 : c ≠ 0) (h : algebraMap _ R c ∈ I) {d : complexPadicIntegers ι} (k : ‖ι d‖ < 1) : algebraMap _ R d ∈ I.radical := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (x := ‖ι c‖) (by simpa) k
  exact ⟨n, by rw [← map_pow]; exact I.mem_of_dvd (map_dvd _ (Model.dvd_iff.2 (by simpa using hn.le))) h⟩

end ArtinSoluble.Z.K.ResidueDiscCover.Pair
